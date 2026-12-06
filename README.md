# Orca Compass

Payment rail intelligence for people and agents. Records and code call the project Orca. How records are
checked: `docs/validator.md`.

```
node scripts/build.mjs      # builds dist/index.html and dist/corpus.json
open dist/index.html        # the reference page
```

`corpus/` is the source of truth. `dist/` is generated. `schema/` is enforced by the build.

The build also writes `dist/data/rails.json`, `dist/data/rails/<rail>.json` and one file per record
at `dist/data/records/<rail>/<id>.json`, so an agent can fetch one code instead of the whole dump.
`dist/data.html` lists everything published. The data is CC BY 4.0; see `LICENSE-DATA.md`.

The code is MIT licensed; see `LICENSE`. Third-party source material stays with its owners;
see `NOTICE`.

Maintained by the Orca Compass project. Data CC BY 4.0, code MIT.
