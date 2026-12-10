# Gauss's Lemniscate Constant, a Second-Order Genus-1 to Genus-0 Zolotarev Phase Transition, and Sharp All-Degree Block-Sensitivity Bounds for Boolean Functions

**Author:** Lluis Eriksson (December 2026)

## Main Results
1. **Exact Continuous Phase Diagram across $\varepsilon \in [0, 1/2)$:**
   - Exact degree ($\varepsilon = 0$): $c_{\mathrm{cont}}(0) = \frac{4}{\varpi^2} = \frac{32\pi}{\Gamma(1/4)^4} = 0.581802456817\dots$ (Gauss's lemniscate constant $\varpi = \pi / \mathrm{AGM}(1, \sqrt{2})$), with overshoot peak $x_p^* = 1 + \pi/\varpi^2$ and finite-$d$ expansion $n_{\mathrm{cont}}(d; 0) = \frac{4}{\varpi^2} d^2 + (1 - \frac{\pi}{\varpi^2}) + O(d^{-2})$.
   - Second-order (Ehrenfest $C^1$) Genus-1 $\to$ Genus-0 phase transition at $\delta_c = \cos((2-\sqrt{3})\pi)$, $\varepsilon_c = 0.100192929519\dots$, $c_{\mathrm{cont}}(\varepsilon_c) = \frac{4(2\sqrt{3}+3)}{3\pi^2} = 0.873267235773\dots$.
   - High-error Genus-0 Chebyshev regime ($\varepsilon_c \le \varepsilon < 1/2$): $c_{\mathrm{cont}}(\varepsilon) = \frac{2}{\pi\arcsin((1-2\varepsilon)/(1+2\varepsilon))}$, giving $c_{\mathrm{cont}}(1/6) = 12/\pi^2$ and $c_{\mathrm{cont}}(1/3) = 2/(\pi\arcsin(1/5)) = 3.161632628450\dots$.
2. **One-Root Chebyshev Surgery:** Explicit zero-elliptic-integral witness achieving $c_{\mathrm{surg}} = 0.581985744459\dots$ ($+0.0315\%$ above $4/\varpi^2$).
3. **Strict Discrete-vs-Continuous Separation & Exact Small-$d$ Optima:**
   - Two-sided exact-$\mathbb{Q}$ separation $n_{\mathrm{cont}}(d; \varepsilon) < n_{\mathrm{disc}}(d; \varepsilon)$ at $(40, 0)$, $(30, 1/6)$, and $(24, 1/3)$.
   - Exact classification $n_{\mathrm{disc}}(1\dots 10; 0) = (1, 3, 6, 10, 15, 21, 29, 38, 47, 58)$, breaking strictly above triangular numbers $\binom{d+1}{2}$ at $d=7$ ($29 > 28$).
4. **Unconditional All-Degree Discrete Bounds (Every Nonconstant Boolean Function $f$):**
   - $\mathrm{bs}(f) \le \frac{293}{500}\deg(f)^2 + 1 = 0.586\,\deg(f)^2 + 1$ (breaking $6/\pi^2 = 0.607927$, $0.61149$, and Wellens $0.8165$)
   - $\mathrm{bs}(f) \le 0.586\,s(f)^4 + 1$ (via Huang 2019) and $Q_E(f) > 0.65314\sqrt{\mathrm{bs}(f) - 1}$
   - $\mathrm{bs}(f) \le \frac{127}{40}\widetilde{\deg}_{1/3}(f)^2 = 3.175\,\widetilde{\deg}_{1/3}(f)^2$ (zero additive constant for all $d \ge 1$, beating Proskurin $4.1028$ and $3.248169$)
   - $Q_{1/3}(f) > 0.28060\sqrt{\mathrm{bs}(f)}$ (zero additive constant, beating Proskurin $0.2468$ and $0.2774$)

## Reproducing All Verification Audits
```bash
# 1. AST-audited 100% zero-float exact-Q verification (all 5 pillars, < 2s)
python3 verify_zero_float.py
pytest -v test_certificates.py

# 2. Pure Init-only Lean 4.36.0 build and axiom audit (0 sorryAx, 0 Classical.choice, 0 ofReduceBool)
cd lean && lake build && lake env lean -DwarningAsError=true LemniscateBsDeg/AuditAxioms.lean
```
