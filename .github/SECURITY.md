# Reporting a security problem

Please do not describe it in a public issue. Use **Report a vulnerability** on the
[security page](https://github.com/omakasekim/Firefly/security) of this repository. Only the maintainer can read what you write there,
and the answer comes in the same place.

If that button is not there, open an issue that only says you have found a security problem, not where or how. You get a private
way to send the rest.

What helps: what an attacker can do, the steps or a small example, the version (`firefly --version`) and the system. Please do
not attach live malware; a description or a harmless file that shows the same is better.

The fix comes with a new release, and the changelog says what it was. Older releases get no fixes.

Worth a report, for example:

- a wrong function that Firefly calls proven. This is the most serious kind, also without an attacker;
- a file that makes Firefly run something, write outside of its folder, crash, or use memory without a limit;
- text in a sample that leaves its block in a prompt, becomes markup in a report, or forges a line of the log;
- a way for an MCP client to read a file outside of the folders given with `--allow`;
- a changed analysis that `firefly verify --sample` accepts.
