#!/usr/bin/env python3
"""One explicitly requested, tool-free subscription/model probe; never retries."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys

from proof_orchestrator.core import Engine, atomic, digest, now
from proof_orchestrator.workers import capability_probe, run_bounded, worker_environment


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--config', required=True)
    p.add_argument('--name', required=True)
    a = p.parse_args()
    if not re.fullmatch('[A-Za-z0-9_-]+', a.name):
        raise ValueError('Unsafe probe name')
    e = Engine(a.config)
    cfg = e.cfg['agents']['claude']
    out = e.runtime / 'recovery-probes' / a.name
    if out.exists():
        raise ValueError('Preserve prior probe; use a fresh name')
    out.mkdir(parents=True)
    env = worker_environment('claude', e.cfg)
    cap = capability_probe('claude', e.cfg)
    receipt = {'agent': 'claude', 'status': 'FAIL', 'model': cfg['model'],
               'capability': cap, 'at': now(), 'auth_method': 'subscription',
               'effective_environment': {k: env.get(k) for k in (
                   'HTTP_PROXY', 'HTTPS_PROXY', 'http_proxy', 'https_proxy', 'ALL_PROXY', 'all_proxy')},
               'home_sha256': hashlib.sha256(env.get('HOME', '').encode()).hexdigest(),
               'credentials_removed': all(k not in env for k in (
                   'ANTHROPIC_API_KEY', 'ANTHROPIC_AUTH_TOKEN', 'ANTHROPIC_BASE_URL')),
               'cwd': cfg['worktree'], 'tools_enabled': False,
               'fallback_enabled': False, 'api_billing_authorized': False}
    if cap['available']:
        argv = [cfg['executable'], '-p', '--model', cfg['model'], '--effort', cfg['effort'],
                '--safe-mode', '--permission-mode', 'dontAsk', '--no-session-persistence',
                '--output-format', 'json', '--tools', '', '--no-chrome', '--strict-mcp-config',
                '--mcp-config', '{"mcpServers":{}}', '--', 'Reply exactly CAPABILITY_OK. Do not use any tool.']
        r = run_bounded(argv, cfg['worktree'], out / 'run', 90, env)
        receipt['run'] = r
        if r['classification'] == 'success':
            data = json.loads(Path(r['stdout_path']).read_text())
            usage = data.get('modelUsage', {})
            # Validate actual resolved model/provider, not a claimed alias or token.
            if (data.get('result', '').strip() == 'CAPABILITY_OK' and usage
                    and all((k.startswith('claude-fable-') if cfg['model']=='fable'
                             else k==cfg['model']) and v.get('provider') == 'firstParty'
                            for k, v in usage.items())):
                receipt.update(status='PASS', resolved_models=list(usage),
                               transcript_path=r['stdout_path'], transcript_sha256=digest(r['stdout_path']))
    atomic(out / 'receipt.json', receipt)
    print(json.dumps({'status': receipt['status'], 'receipt': str(out / 'receipt.json'),
                      'resolved_models': receipt.get('resolved_models', [])}))
    return 0 if receipt['status'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
