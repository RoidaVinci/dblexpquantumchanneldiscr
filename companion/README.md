# Quantum Feedback

[Interactive companion](dist/Quantum_Feedback.html) to [Doubly Exponential Quantum Channel Discrimination with One Qubit of Memory](../paper/Quantum_Discrimination_and_Memory.pdf).

Open `dist/Quantum_Feedback.html` in a browser. The single file includes the paper, figures, scripts and fonts.

The simulation uses the spin detector in Appendix B.1. The main sequence follows Eq. (4). The missing-sign experiment uses the optimized two-call protocol in B.3 and the data for Figure 2.

## Build

Run in `companion/` with Node.js 22 and npm.

```sh
npm ci
npm test
npm run build
```

## Browser tests

```sh
npm install --no-save --package-lock=false playwright
npx playwright install chromium
node test/browser.mjs
node test/playback.mjs
node test/climb.mjs
node test/regimes.mjs
node test/epilogue.mjs
node test/spins.mjs
```

The tests accept `PW_ROOT` and `CHROME_PATH` for local installations. To regenerate the instrument image, run `node graphics/bake.mjs` before building.

[Third-party notices](NOTICE.txt)
