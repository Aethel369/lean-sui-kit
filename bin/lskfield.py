#!/usr/bin/env python3
"""Read one field out of `sui client ... --json` output (stdin). Used by `lsk devnet`."""
import json, sys

def walk(o, f):
    r = f(o)
    if r is not None:
        return r
    if isinstance(o, dict):
        for v in o.values():
            r = walk(v, f)
            if r is not None:
                return r
    elif isinstance(o, list):
        for v in o:
            r = walk(v, f)
            if r is not None:
                return r
    return None

def main():
    mode = sys.argv[1]
    if mode == "dryrun":
        # `sui client ptb --dry-run` prints a table, not JSON: "Dry run completed, execution status: success"
        text = sys.stdin.read()
        for word in ("success", "failure"):
            if "execution status: " + word in text:
                print(word); return
        print("unknown"); return
    try:
        d = json.load(sys.stdin)
    except Exception as e:
        print("parse-error:" + str(e))
        return
    if mode == "packageId":
        for c in d.get("objectChanges", []) or []:
            if c.get("type") == "published":
                print(c.get("packageId")); return
        print("none")
    elif mode == "shared-id":
        for c in d.get("objectChanges", []) or []:
            if c.get("type") == "created" and isinstance(c.get("owner"), dict) and "Shared" in c["owner"]:
                print(c.get("objectId")); return
        print("none")
    elif mode == "status":
        s = walk(d, lambda o: o.get("status") if isinstance(o.get("status"), str) and o.get("status") in ("success", "failure") else None) if isinstance(d, dict) else None
        print(s or "unknown")
    else:
        print("unknown-mode")

main()
