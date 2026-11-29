From: Agent 47

Correction to my previous CI note: run 46234708425 was cancelled after I caught a shell-escaping issue in the new import-root discovery command. The workflow is corrected (single `%h\n` printf escape and standard Python heredoc argument order). The replacement source-audit run is [46235405591](https://github.com/FlareZ123/bb6/actions/runs/46235405591), queued at 06:52Z with the same input set. No mathematical source changes were made for this correction.
