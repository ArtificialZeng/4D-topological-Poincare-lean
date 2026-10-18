#!/usr/bin/env python3
"""Optional AXLE cloud assistance, never a local proof acceptance gate.

Explicit upload only: check|verify|states|repair FILE --out NEWDIR --send-to-axle.
Uses the SDK1.9.0 request schema with stdlib one-shot HTTP (no SDK retry,
auth/environment lookup or dependency installation). Python3.9+; no extra package.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import threading
import time

ENDPOINT = "https://axle.axiommath.ai"
ENVIRONMENT = "lean-4.35.0"
API_KEY = ""  # Anonymous, fixed: never read a token or API-key environment variable.
MAX_SOURCE_BYTES = 128 * 1024
HTTP_TIMEOUT = 30
CALL_TIMEOUT = 60
MAX_RESPONSE_BYTES = 8 * 1024 * 1024
OPERATIONS = {"check": "check", "verify": "verify_proof", "states": "extract_proof_states", "repair": "repair_proofs"}
REPAIRS = {"apply_terminal_tactics", "remove_extraneous_tactics"}
TACTICS = {"omega", "simp", "simp_all", "aesop", "rfl", "norm_num", "linarith", "nlinarith", "tauto", "decide", "assumption", "trivial"}
_ACTIVE = threading.Lock()

# A separate bounded child makes the60s wall limit effective even during DNS/SSL/read.
# One urllib open, redirects disabled, no proxy/netrc/token discovery, no retry.
_HTTP_CHILD = r"""
import json,sys,urllib.request,urllib.error
x=json.load(sys.stdin)
assert x['operation'] in {'check','verify_proof','extract_proof_states','repair_proofs'}
assert x['request']['environment']=='lean-4.35.0' and x['request']['ignore_imports'] is False
class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,*a,**k): return None
opener=urllib.request.build_opener(urllib.request.ProxyHandler({}),NoRedirect())
req=urllib.request.Request('https://axle.axiommath.ai/api/v1/'+x['operation'],
 data=json.dumps(x['request']).encode(),headers={'Content-Type':'application/json','X-Request-Source':'lean4d-auxiliary-anonymous'},method='POST')
try:
 try: response=opener.open(req,timeout=30)
 except urllib.error.HTTPError as e: response=e
 with response:
  body=response.read(8*1024*1024+1)
  sys.stdout.buffer.write(str(response.code).encode()+b'\n'+body)
  sys.exit(0 if len(body)<=8*1024*1024 else 3)
except Exception as e:
 sys.stdout.buffer.write(b'0\n'+json.dumps({'transport_error':type(e).__name__,'message':str(e)}).encode())
 sys.exit(1)
"""

class InputError(ValueError):
    pass


def _masked(text):
    """Mask comments/strings (including nested comments), retain line positions."""
    out = list(text); i = 0; depth = 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i): out[i:i+2] = "  "; depth += 1; i += 2
            elif text.startswith("-/", i): out[i:i+2] = "  "; depth -= 1; i += 2
            else:
                if text[i] != "\n": out[i] = " "
                i += 1
        elif text.startswith("/-", i): out[i:i+2] = "  "; depth = 1; i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i); j = len(text) if j < 0 else j
            out[i:j] = " " * (j-i); i = j
        elif text[i] == '"':
            out[i] = " "; i += 1
            while i < len(text):
                c = text[i]; out[i] = "\n" if c == "\n" else " "; i += 1
                if c == "\\" and i < len(text): out[i] = " "; i += 1
                elif c == '"': break
        else: i += 1
    if depth: raise InputError("Unclosed block comment; provide a standalone Lean file")
    return "".join(out)


def exact_imports(text):
    """Conservative header reader; never rewrites imports or reads dependencies."""
    result = []; pending = False; header = True
    commands = {"open", "namespace", "section", "end", "variable", "variables", "universe", "universes", "theorem", "lemma", "def", "abbrev", "example", "instance", "structure", "class", "inductive", "noncomputable", "set_option", "attribute", "private", "public", "protected", "opaque", "axiom", "unsafe", "mutual", "notation", "syntax", "macro", "elab", "initialize"}
    for line in _masked(text).splitlines():
        line = line.strip()
        if not line: continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)?import\b(.*)", line)
        if match:
            if not header: raise InputError("Import outside the standalone header")
            words = match.group(1).split(); pending = True
        elif header and line in {"module", "prelude"}: continue
        elif pending and header and re.match(r"[A-Za-z_]", line) and line.split()[0] not in commands:
            words = line.split()
        else:
            header = False
            if re.search(r"\bimport\b", line): raise InputError("Unrecognized import syntax")
            continue
        for name in words:
            if not re.fullmatch(r"(?:Mathlib|Lean|Std|Init)(?:\.[A-Za-z_][A-Za-z_0-9]*)*", name):
                raise InputError("Custom/unsupported import refused: " + name)
            result.append(name)
    if pending and not result: raise InputError("Empty import declaration")
    return result


def _read_source(path):
    p = Path(path).absolute()
    if p.suffix != ".lean": raise InputError("Only an explicitly named .lean file is accepted")
    fd = os.open(str(p), os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0))
    with os.fdopen(fd, "rb") as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode): raise InputError("Input must be a regular file")
        data = stream.read(MAX_SOURCE_BYTES + 1)
    if len(data) > MAX_SOURCE_BYTES: raise InputError("Each source must be at most128KiB")
    text = data.decode("utf-8")
    return {"path": str(p), "content": text, "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data), "imports": exact_imports(text)}


def _has_holes_or_axioms(text):
    return bool(re.search(r"\b(?:sorry|admit|sorryAx|axiom)\b", _masked(text)))


def _request_once(operation, request):
    """No shell/model/auth helper; fixed endpoint in child, one attempted HTTP call."""
    proc = subprocess.run([sys.executable, "-c", _HTTP_CHILD],
        input=json.dumps({"operation": operation, "request": request}).encode(),
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=CALL_TIMEOUT,
        env={"PATH": os.defpath, "LANG": "C.UTF-8"})
    first, sep, body = proc.stdout.partition(b"\n")
    if not sep or not first.isdigit(): raise RuntimeError("Malformed one-shot HTTP child result")
    return int(first), body, proc.returncode


def _messages_clean(response):
    for key in ("lean_messages", "tool_messages"):
        value = response.get(key, {})
        if not isinstance(value, dict) or value.get("errors", []) != []: return False
    return True


def assist(operation, source_path, output_path, *, send_to_axle=False, statement_path=None,
           repairs=None, terminal_tactics=None):
    """One explicit auxiliary request; proof_accepted is ALWAYS false."""
    if send_to_axle is not True: raise InputError("Cloud transfer requires explicit --send-to-axle")
    if operation not in OPERATIONS: raise InputError("Unsupported operation")
    source = _read_source(source_path)
    statement = _read_source(statement_path) if statement_path is not None else None
    if operation == "verify":
        if statement is None: raise InputError("verify needs a separate --statement file")
        if Path(source['path']).resolve() == Path(statement['path']).resolve() or source['sha256'] == statement['sha256']:
            raise InputError("Provide an independent statement, not the same proof file")
    elif statement is not None: raise InputError("--statement applies only to verify")
    repairs = list(repairs or []); tactics = list(terminal_tactics or [])
    if operation == "repair":
        if not repairs or not set(repairs) <= REPAIRS: raise InputError("Choose only the two explicit supported repairs")
        if len(set(repairs)) != len(repairs): raise InputError("Duplicate repair operation")
        if not set(tactics) <= TACTICS: raise InputError("Unsupported terminal tactic; sorry/axioms are never inserted")
        if ("apply_terminal_tactics" in repairs) != bool(tactics): raise InputError("apply_terminal_tactics requires explicit --terminal-tactic")
    elif repairs or tactics: raise InputError("Repair options apply only to repair")
    request = {"content": source['content'], "environment": ENVIRONMENT, "ignore_imports": False, "timeout_seconds": HTTP_TIMEOUT}
    if operation == "check": request["theorems_only"] = False
    elif operation == "verify": request.update(formal_statement=statement['content'], permitted_sorries=[], allow_statement_axioms=False, allow_bv_decide=False)
    elif operation == "repair": request.update(repairs=repairs, terminal_tactics=tactics, theorems_only=False)
    if not _ACTIVE.acquire(blocking=False): raise InputError("One auxiliary call is already active in this process")
    start = time.monotonic(); out = Path(output_path).absolute()
    try:
        out.mkdir(mode=0o700)  # Atomic refusal if any file/directory/symlink already exists.
        def save(name, value):
            with (out / name).open("x", encoding="utf-8") as f: json.dump(value, f, ensure_ascii=False, indent=2); f.write("\n")
        (out / "source.lean").write_text(source['content'], encoding="utf-8")
        if statement: (out / "statement.lean").write_text(statement['content'], encoding="utf-8")
        save("request.json", {"endpoint": ENDPOINT, "operation": OPERATIONS[operation], "request": request})
        result = {"status": "CLOUD_AUXILIARY_ERROR", "helper_ok": False, "proof_accepted": False,
            "local_final_gate_required": True, "endpoint": ENDPOINT, "environment": ENVIRONMENT,
            "authentication": "anonymous/api_key=''", "retries": 0, "max_concurrency": 1,
            "timeout_seconds": CALL_TIMEOUT, "request_timeout_seconds": HTTP_TIMEOUT,
            "source": {k:v for k,v in source.items() if k != "content"},
            "statement": {k:v for k,v in statement.items() if k != "content"} if statement else None}
        try:
            status, body, code = _request_once(OPERATIONS[operation], request)
            result.update(http_status=status, transport_exit_code=code)
            try:
                raw = json.loads(body)
                raw_name = "raw-response.json"
            except (ValueError, UnicodeError): raw = None; raw_name = "raw-response.txt"
            with (out / raw_name).open("xb") as f: f.write(body)
            result['raw_response_sha256'] = hashlib.sha256(body).hexdigest()
            if status != 200 or code != 0 or not isinstance(raw, dict): raise RuntimeError("HTTP/transport/JSON failure; no retry")
            if any(k in raw for k in ("error", "user_error", "internal_error", "error_type")): raise RuntimeError("AXLE reported an error")
            if operation in {"check", "verify"}:
                result['helper_ok'] = raw.get('okay') is True and raw.get('failed_declarations') == [] and _messages_clean(raw) and not _has_holes_or_axioms(source['content'])
                result['status'] = "AUXILIARY_CHECK_OK_NOT_ACCEPTANCE" if result['helper_ok'] else "AUXILIARY_CHECK_REJECTED"
            elif operation == "states":
                states = raw.get('proof_states')
                if not isinstance(states, list): raise RuntimeError("Missing proof-state list")
                result['states_by_line'] = [{"line": x['line'], "proof_state": x['proof_state']} for x in states
                    if isinstance(x, dict) and type(x.get('line')) is int and x['line'] > 0 and isinstance(x.get('proof_state'), str)]
                result['status'] = "DIAGNOSTICS_ONLY_NOT_ACCEPTANCE"
            else:
                candidate = raw.get('content')
                if raw.get('okay') is not True or not _messages_clean(raw) or not isinstance(candidate, str): raise RuntimeError("No successful repair candidate")
                if len(candidate.encode()) > MAX_SOURCE_BYTES or _has_holes_or_axioms(candidate): raise RuntimeError("Repair candidate contains holes/axioms or exceeds size bound")
                if exact_imports(candidate) != source['imports']: raise RuntimeError("Repair changed exact imports")
                (out / "repair-candidate.lean").write_text(candidate, encoding="utf-8")
                result.update(status="REPAIR_CANDIDATE_NOT_VERIFIED", helper_ok=True, candidate_sha256=hashlib.sha256(candidate.encode()).hexdigest())
        except Exception as exc:
            result.update(error_type=type(exc).__name__, error=str(exc))
            if isinstance(exc, subprocess.TimeoutExpired): result['remote_completion_unknown'] = True
        result['elapsed_seconds'] = time.monotonic() - start
        save("result.json", result)
        return result
    finally: _ACTIVE.release()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=OPERATIONS)
    parser.add_argument("source", help="Explicit standalone Lean file; ≤128KiB; never reads dependencies")
    parser.add_argument("--out", required=True, help="New output directory (existing parent); never overwritten")
    parser.add_argument("--send-to-axle", action="store_true", help="Explicitly transmit ONLY the named source/statement to the anonymous AXLE cloud")
    parser.add_argument("--statement", help="Independent standalone Lean statement, verify only; placeholders allowed here")
    parser.add_argument("--repair", action="append", choices=sorted(REPAIRS))
    parser.add_argument("--terminal-tactic", action="append", choices=sorted(TACTICS))
    args = parser.parse_args(argv)
    try:
        r = assist(args.operation, args.source, args.out, send_to_axle=args.send_to_axle,
            statement_path=args.statement, repairs=args.repair, terminal_tactics=args.terminal_tactic)
    except (InputError, OSError, UnicodeError) as exc:
        print("Refused before cloud call: " + str(exc), file=sys.stderr); return 2
    print(json.dumps({k:r[k] for k in ('status','helper_ok','proof_accepted','elapsed_seconds')}, ensure_ascii=False))
    for row in r.get('states_by_line', []): print(json.dumps(row, ensure_ascii=False))
    return 0 if r['helper_ok'] or r['status'] == 'DIAGNOSTICS_ONLY_NOT_ACCEPTANCE' else 1

if __name__ == "__main__":
    sys.exit(main())
