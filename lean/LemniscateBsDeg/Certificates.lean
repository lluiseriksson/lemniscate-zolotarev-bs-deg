import LemniscateBsDeg.DividedDiff

namespace LemniscateBsDeg

/-! ## Kernel-Verified Exact Lagrange Dual Certificates (ε = 0, c = 293/500, d = 1..14) -/

theorem cert_eps0_d1 : checkLagrangeCert 1 2 1 1 [2] = true := by decide
theorem cert_eps0_d2 : checkLagrangeCert 2 4 1 1 [2, 4] = true := by decide
theorem cert_eps0_d3 : checkLagrangeCert 3 7 1 1 [2, 5, 7] = true := by decide
theorem cert_eps0_d4 : checkLagrangeCert 4 11 1 1 [2, 6, 9, 11] = true := by decide
theorem cert_eps0_d5 : checkLagrangeCert 5 16 1 1 [2, 6, 10, 14, 16] = true := by decide
theorem cert_eps0_d6 : checkLagrangeCert 6 23 1 1 [2, 6, 12, 17, 21, 23] = true := by decide
theorem cert_eps0_d7 : checkLagrangeCert 7 30 1 1 [2, 6, 12, 18, 24, 28, 30] = true := by decide
theorem cert_eps0_d8 : checkLagrangeCert 8 39 1 1 [2, 6, 12, 20, 27, 33, 37, 39] = true := by decide
theorem cert_eps0_d9 : checkLagrangeCert 9 49 1 1 [2, 6, 12, 20, 29, 37, 43, 47, 49] = true := by decide
theorem cert_eps0_d10 : checkLagrangeCert 10 60 1 1 [2, 6, 12, 21, 30, 39, 48, 54, 58, 60] = true := by decide
theorem cert_eps0_d11 : checkLagrangeCert 11 72 1 1 [2, 6, 12, 21, 31, 41, 51, 60, 66, 70, 72] = true := by decide
theorem cert_eps0_d12 : checkLagrangeCert 12 86 1 1 [2, 6, 13, 22, 32, 43, 54, 64, 73, 80, 84, 86] = true := by decide
theorem cert_eps0_d13 : checkLagrangeCert 13 101 1 1 [2, 6, 13, 22, 33, 44, 57, 68, 79, 88, 95, 99, 101] = true := by decide
theorem cert_eps0_d14 : checkLagrangeCert 14 116 1 1 [2, 6, 13, 22, 33, 45, 58, 71, 83, 94, 103, 110, 114, 116] = true := by decide

/-! ## Kernel-Verified Exact Lagrange Dual Certificates (ε = 1/3, c = 127/40, d = 1..10) -/

theorem cert_eps3_d1 : checkLagrangeCert 1 4 1 5 [4] = true := by decide
theorem cert_eps3_d2 : checkLagrangeCert 2 13 1 5 [6, 13] = true := by decide
theorem cert_eps3_d3 : checkLagrangeCert 3 29 1 5 [6, 21, 29] = true := by decide
theorem cert_eps3_d4 : checkLagrangeCert 4 51 1 5 [6, 25, 43, 51] = true := by decide
theorem cert_eps3_d5 : checkLagrangeCert 5 80 1 5 [6, 27, 52, 72, 80] = true := by decide
theorem cert_eps3_d6 : checkLagrangeCert 6 115 1 5 [6, 28, 57, 86, 107, 115] = true := by decide
theorem cert_eps3_d7 : checkLagrangeCert 7 156 1 5 [6, 28, 60, 95, 126, 148, 156] = true := by decide
theorem cert_eps3_d8 : checkLagrangeCert 8 204 1 5 [6, 29, 62, 101, 141, 174, 196, 204] = true := by decide
theorem cert_eps3_d9 : checkLagrangeCert 9 258 1 5 [6, 29, 63, 106, 151, 193, 228, 250, 258] = true := by decide
theorem cert_eps3_d10 : checkLagrangeCert 10 318 1 5 [6, 29, 64, 109, 158, 208, 252, 287, 310, 318] = true := by decide

/-! ## Kernel-Verified Matching Sharp Primal-Dual Optima n_disc(1..7; 0) = [1,3,6,10,15,21,29] -/
/-! Proves exact break away from triangular numbers C(d+1,2) at d = 7 (29 > 28)! -/

theorem sharp_dual_eps0_d1 : checkLagrangeCert 1 2 1 1 [2] = true := by decide
theorem sharp_primal_eps0_d1 : checkPrimalEps0 1 1 [(1, 2), (1, 2)] = true := by decide
theorem sharp_dual_eps0_d2 : checkLagrangeCert 2 4 1 1 [2, 4] = true := by decide
theorem sharp_primal_eps0_d2 : checkPrimalEps0 2 3 [(9, 16), (0, 1), (-9, 16)] = true := by decide
theorem sharp_dual_eps0_d3 : checkLagrangeCert 3 7 1 1 [2, 5, 7] = true := by decide
theorem sharp_primal_eps0_d3 : checkPrimalEps0 3 6 [(1, 2), (-1, 16), (0, 1), (9, 16)] = true := by decide
theorem sharp_dual_eps0_d4 : checkLagrangeCert 4 11 1 1 [2, 6, 9, 11] = true := by decide
theorem sharp_primal_eps0_d4 : checkPrimalEps0 4 10 [(625, 1152), (0, 1), (0, 1), (0, 1), (-625, 1152)] = true := by decide
theorem sharp_dual_eps0_d5 : checkLagrangeCert 5 16 1 1 [2, 6, 10, 14, 16] = true := by decide
theorem sharp_primal_eps0_d5 : checkPrimalEps0 5 15 [(38092528125, 75937571756), (-3659428125, 75937571756), (3796875, 18984392939), (338681250, 18984392939), (-535359375, 75937571756), (39877059375, 75937571756)] = true := by decide
theorem sharp_dual_eps0_d6 : checkLagrangeCert 6 22 1 1 [2, 6, 11, 16, 20, 22] = true := by decide
theorem sharp_primal_eps0_d6 : checkPrimalEps0 6 21 [(166364039079, 317658560542), (-1356375321, 317658560542), (6210102465, 317658560542), (771895089, 317658560542), (-6356222523, 317658560542), (3942065043, 317658560542), (-81430167105, 158829280271)] = true := by decide
theorem sharp_dual_eps0_d7 : checkLagrangeCert 7 30 1 1 [2, 6, 12, 18, 24, 28, 30] = true := by decide
theorem sharp_primal_eps0_d7 : checkPrimalEps0 7 29 [(432454399066630, 862500492989339), (-55975848622705, 1725000985978678), (517496289270, 862500492989339), (-14783143996813, 862500492989339), (-1949236022917, 862500492989339), (20078856023676, 862500492989339), (-6399704110639, 1725000985978678), (450515019562153, 862500492989339)] = true := by decide

theorem triangular_break_at_d7 : (29 : Nat) > (7 * 8) / 2 := by decide

end LemniscateBsDeg
