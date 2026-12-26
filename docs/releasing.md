# Releasing

1. Set the version in `lakefile.toml` and `Lydite/Emit.lean`, update the table in [supported.md](supported.md#lean-version) and "Getting started" in the README, and merge.
2. Tag the merged commit and push the tag: `git tag v0.1.0 && git push origin v0.1.0`.
3. The Release workflow packs `lydite` for each platform, runs the examples with each packed binary, and opens a draft release with the archives and `SHA256SUMS`. It fails if the tag and `lydite --version` differ. To run it again for a tag, delete its old draft first.
4. Read the draft on GitHub and publish it.

`bundle exec rake package` makes the archive for your own machine in `tmp/package`. A pull request that touches packaging or a `lean-toolchain` builds the archives without a release.
