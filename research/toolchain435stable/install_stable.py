from pathlib import Path, PurePosixPath
import json, hashlib, subprocess, datetime, os, platform, time
root=Path(__file__).resolve().parents[2]
ev=root/'research/toolchain435stable'
meta=json.loads((ev/'release-metadata.json').read_text())
asset=meta['asset']; expected=asset['digest']
assert meta['release_tag']=='v4.35.0' and not meta['draft'] and not meta['prerelease']
assert expected.startswith('sha256:')
expected=expected.removeprefix('sha256:')
assert asset['browser_download_url']=='https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-darwin_aarch64.tar.zst'
assert platform.system()=='Darwin' and platform.machine()=='arm64'
toolchains=root/'toolchains'; archive=toolchains/asset['name']; part=archive.with_suffix(archive.suffix+'.part')
record={'official_release_url':meta['release_html_url'],'official_asset_url':asset['browser_download_url'],'official_api_url':meta['official_api_url'],'asset_id':asset['id'],'expected_size':asset['size'],'expected_sha256':expected,'started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'host':{'system':platform.system(),'machine':platform.machine()},'old_project_and_reference_sources_modified':False}
def save(): (ev/'installation.json').write_text(json.dumps(record,indent=2)+'\n')
def digest(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for b in iter(lambda:f.read(8*1024*1024),b''):h.update(b)
 return h.hexdigest()
save()
if not archive.exists():
 print('Downloading official release asset',asset['name'],asset['size'],'bytes',flush=True)
 with (ev/'download.log').open('w') as log:
  p=subprocess.run(['curl','--fail','--location','--retry','3','--continue-at','-','--output',str(part),asset['browser_download_url']],stdout=log,stderr=log)
 record['download_exit_code']=p.returncode;save();assert p.returncode==0
 record['downloaded_size']=part.stat().st_size;record['downloaded_sha256']=digest(part)
 save();assert record['downloaded_size']==asset['size'];assert record['downloaded_sha256']==expected
 part.rename(archive)
else:
 record['downloaded_size']=archive.stat().st_size;record['downloaded_sha256']=digest(archive)
 save();assert record['downloaded_size']==asset['size'];assert record['downloaded_sha256']==expected
print('Official SHA-256 verified:',record['downloaded_sha256'],flush=True)
record['sha256_verified']=True;save()
p=subprocess.run(['tar','-tf',str(archive)],capture_output=True,text=True)
(ev/'archive-list.log').write_text(p.stdout+p.stderr);assert p.returncode==0
entries=p.stdout.splitlines();prefix='lean-4.35.0-darwin_aarch64'
assert entries and all(not PurePosixPath(x).is_absolute() and '..' not in PurePosixPath(x).parts and PurePosixPath(x).parts[0]==prefix for x in entries)
record['archive_entries']=len(entries);record['archive_paths_verified']=True;save()
target=toolchains/prefix
if not target.exists():
 staging=toolchains/'.lean-4.35.0-stable-extraction'
 staging.mkdir(exist_ok=True)
 print('Extracting verified official archive',flush=True)
 with (ev/'extraction.log').open('w') as log:
  p=subprocess.run(['tar','-xf',str(archive),'-C',str(staging)],stdout=log,stderr=log)
 record['extraction_exit_code']=p.returncode;save();assert p.returncode==0
 (staging/prefix).rename(target)
 if not list(staging.iterdir()):staging.rmdir()
record['installation_path']=str(target)
versions={}
for program in ['lean','lake']:
 p=subprocess.run([str(target/'bin'/program),'--version'],capture_output=True,text=True)
 (ev/(program+'-version.log')).write_text(p.stdout+p.stderr);assert p.returncode==0
 versions[program]=p.stdout.strip()
assert '4.35.0' in versions['lean'] and 'rc' not in versions['lean'].lower()
record['versions']=versions
p=subprocess.run(['file',str(target/'bin/lean')],capture_output=True,text=True);record['lean_binary_file_description']=p.stdout.strip();(ev/'binary-file.log').write_text(p.stdout+p.stderr)
record['lean_binary_sha256']=digest(target/'bin/lean');record['lake_binary_sha256']=digest(target/'bin/lake')
record['completed_at_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();record['status']='installed_and_verified';save()
print(json.dumps({'status':record['status'],'path':record['installation_path'],'versions':versions,'archive_sha256':record['downloaded_sha256']},indent=2),flush=True)
