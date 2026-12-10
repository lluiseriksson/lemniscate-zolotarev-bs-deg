/-
  LemniscateBsDeg/DividedDiff.lean
  Pure Init-only Lean 4.36.0 formalization (0 Mathlib, 0 Classical.choice, 0 sorry):
  1. Exact ordered rational field QRat (Int numerator, positive Nat denominator).
  2. Exact Lagrange Dual Obstruction Theorem (All degrees d, all ε ∈ [0, 1/2)).
  3. Pure-algebraic (zero-IVT) Sign-Alternation Witness Contradiction Theorem.
  4. Computable exact-integer Lagrange dual & Chebyshev primal certificate checkers.
-/

namespace LemniscateBsDeg

/-- Exact rational numbers without Quotient/Classical.choice. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRat

def ofInt (z : Int) : QRat := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩
def mkPos (num : Int) (den : Nat) (h : 0 < den) : QRat := ⟨num, den, h⟩

def zero : QRat := ofInt 0
def one : QRat := ofInt 1

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : QRat) : QRat := add a (neg b)

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def eqv (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : QRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

infixl:65 " +q " => QRat.add
infixl:65 " -q " => QRat.sub
infixl:70 " *q " => QRat.mul
prefix:75 "-q " => QRat.neg
infix:50 " ≈q " => QRat.eqv
infix:50 " ≤q " => QRat.le
infix:50 " <q " => QRat.lt

theorem den_int_pos (a : QRat) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem eqv_refl (a : QRat) : a ≈q a := rfl

theorem eqv_symm {a b : QRat} (h : a ≈q b) : b ≈q a := h.symm

theorem eqv_trans {a b c : QRat} (h1 : a ≈q b) (h2 : b ≈q c) : a ≈q c := by
  unfold eqv at *
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right (by omega) hmul

theorem add_comm (a b : QRat) : (a +q b) ≈q (b +q a) := by
  unfold eqv add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * ↑b.den) (b.num * ↑a.den), Int.mul_comm (↑b.den) (↑a.den)]

theorem add_zero (a : QRat) : (a +q zero) ≈q a := by
  unfold eqv add zero ofInt; simp

theorem zero_add (a : QRat) : (zero +q a) ≈q a :=
  eqv_trans (add_comm zero a) (add_zero a)

theorem add_congr {a a' b b' : QRat} (ha : a ≈q a') (hb : b ≈q b') :
    (a +q b) ≈q (a' +q b') := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  calc (a.num * ↑b.den + b.num * ↑a.den) * (↑a'.den * ↑b'.den)
      = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) + (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
        rw [Int.add_mul]
        have p1 : a.num * ↑b.den * (↑a'.den * ↑b'.den) = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by
          rw [← Int.mul_assoc, Int.mul_right_comm a.num (↑b.den) (↑a'.den), Int.mul_assoc]
        have p2 : b.num * ↑a.den * (↑a'.den * ↑b'.den) = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
          rw [Int.mul_comm (↑a'.den) (↑b'.den), ← Int.mul_assoc, Int.mul_right_comm b.num (↑a.den) (↑b'.den),
              Int.mul_assoc]
        rw [p1, p2]
    _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) + (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by
        rw [ha, hb]
    _ = (a'.num * ↑b'.den + b'.num * ↑a'.den) * (↑a.den * ↑b.den) := by
        rw [Int.add_mul]
        have q1 : a'.num * ↑b'.den * (↑a.den * ↑b.den) = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) := by
          rw [← Int.mul_assoc, Int.mul_right_comm a'.num (↑b'.den) (↑a.den), Int.mul_assoc,
              Int.mul_comm (↑b'.den) (↑b.den)]
        have q2 : b'.num * ↑a'.den * (↑a.den * ↑b.den) = (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by
          rw [Int.mul_comm (↑a.den) (↑b.den), ← Int.mul_assoc, Int.mul_right_comm b'.num (↑a'.den) (↑b.den),
              Int.mul_assoc, Int.mul_comm (↑a'.den) (↑a.den)]
        rw [q1, q2]

theorem mul_comm (a b : QRat) : (a *q b) ≈q (b *q a) := by
  unfold eqv mul
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (↑b.den) (↑a.den)]

theorem mul_one (a : QRat) : (a *q one) ≈q a := by
  unfold eqv mul one ofInt; simp

theorem mul_zero (a : QRat) : (a *q zero) ≈q zero := by
  unfold eqv mul zero ofInt; simp

theorem mul_add (a b c : QRat) : (a *q (b +q c)) ≈q ((a *q b) +q (a *q c)) := by
  unfold eqv mul add
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have p1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
            a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by
    rw [Int.mul_comm (↑a.den * ↑b.den) (↑a.den * ↑c.den)]
    simp only [Int.mul_assoc]
    have s1 : (c.den : Int) * (↑a.den * (↑c.den * (↑a.den * ↑b.den))) =
              (a.den : Int) * (↑c.den * (↑a.den * (↑b.den * ↑c.den))) := by
      rw [Int.mul_left_comm (↑c.den) (↑a.den), Int.mul_left_comm (↑c.den) (↑c.den),
          Int.mul_left_comm (↑c.den) (↑a.den), Int.mul_comm (↑c.den) (↑b.den)]
    rw [s1]
  have p2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
            a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by
    simp only [Int.mul_assoc]
    have s2 : (b.den : Int) * (↑a.den * (↑b.den * (↑a.den * ↑c.den))) =
              (a.den : Int) * (↑b.den * (↑a.den * (↑b.den * ↑c.den))) := by
      rw [Int.mul_left_comm (↑b.den) (↑a.den), Int.mul_left_comm (↑b.den) (↑b.den),
          Int.mul_left_comm (↑b.den) (↑a.den)]
    rw [s2]
  rw [p1, p2]

theorem mul_neg (a b : QRat) : (a *q (-q b)) ≈q (-q (a *q b)) := by
  unfold eqv mul neg; simp [Int.mul_neg]

theorem le_refl (a : QRat) : a ≤q a := Int.le_refl _

theorem le_of_eqv {a b : QRat} (h : a ≈q b) : a ≤q b := Int.le_of_eq h

theorem le_trans {a b c : QRat} (h1 : a ≤q b) (h2 : b ≤q c) : a ≤q c := by
  unfold le at *
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have m1 : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * ↑c.den * ↑a.den ≤ c.num * ↑b.den * ↑a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have m3 : a.num * ↑c.den * ↑b.den ≤ c.num * ↑a.den * ↑b.den := by
    rw [Int.mul_right_comm a.num (↑c.den) (↑b.den), Int.mul_right_comm c.num (↑a.den) (↑b.den)]
    rw [Int.mul_right_comm b.num (↑c.den) (↑a.den)] at m2
    exact Int.le_trans m1 m2
  exact Int.le_of_mul_le_mul_right m3 hb

theorem lt_of_le_of_lt {a b c : QRat} (h1 : a ≤q b) (h2 : b <q c) : a <q c := by
  unfold le lt at *
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have m1 : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * ↑c.den * ↑a.den < c.num * ↑b.den * ↑a.den :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have m3 : a.num * ↑c.den * ↑b.den < c.num * ↑a.den * ↑b.den := by
    rw [Int.mul_right_comm a.num (↑c.den) (↑b.den), Int.mul_right_comm c.num (↑a.den) (↑b.den)]
    rw [Int.mul_right_comm b.num (↑c.den) (↑a.den)] at m2
    exact Int.lt_of_le_of_lt m1 m2
  exact Int.lt_of_mul_lt_mul_right m3 (by omega)

theorem lt_of_lt_of_le {a b c : QRat} (h1 : a <q b) (h2 : b ≤q c) : a <q c := by
  unfold le lt at *
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have m1 : a.num * ↑b.den * ↑c.den < b.num * ↑a.den * ↑c.den :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have m2 : b.num * ↑c.den * ↑a.den ≤ c.num * ↑b.den * ↑a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have m3 : a.num * ↑c.den * ↑b.den < c.num * ↑a.den * ↑b.den := by
    rw [Int.mul_right_comm a.num (↑c.den) (↑b.den), Int.mul_right_comm c.num (↑a.den) (↑b.den)]
    rw [Int.mul_right_comm b.num (↑c.den) (↑a.den)] at m2
    exact Int.lt_of_lt_of_le m1 m2
  exact Int.lt_of_mul_lt_mul_right m3 (by omega)

theorem lt_irrefl (a : QRat) (h : a <q a) : False := by
  unfold lt at h; omega

theorem not_lt_of_eqv {a b : QRat} (he : a ≈q b) (hl : a <q b) : False := by
  unfold eqv lt at *; omega

theorem add_le_add {a b c d : QRat} (h1 : a ≤q b) (h2 : c ≤q d) : (a +q c) ≤q (b +q d) := by
  unfold le add at *
  simp only [Int.natCast_mul]
  have ha := den_int_pos a; have hb := den_int_pos b
  have hc := den_int_pos c; have hd := den_int_pos d
  have m1 : a.num * ↑b.den * (↑c.den * ↑d.den) ≤ b.num * ↑a.den * (↑c.den * ↑d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (by omega))
  have m2 : c.num * ↑d.den * (↑a.den * ↑b.den) ≤ d.num * ↑c.den * (↑a.den * ↑b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (by omega) (by omega))
  have e1 : (a.num * ↑c.den + c.num * ↑a.den) * (↑b.den * ↑d.den) =
            a.num * ↑b.den * (↑c.den * ↑d.den) + c.num * ↑d.den * (↑a.den * ↑b.den) := by
    rw [Int.add_mul]
    have r1 : a.num * ↑c.den * (↑b.den * ↑d.den) = a.num * ↑b.den * (↑c.den * ↑d.den) := by
      rw [← Int.mul_assoc, Int.mul_right_comm a.num (↑c.den) (↑b.den), Int.mul_assoc]
    have r2 : c.num * ↑a.den * (↑b.den * ↑d.den) = c.num * ↑d.den * (↑a.den * ↑b.den) := by
      rw [Int.mul_comm (↑b.den) (↑d.den), ← Int.mul_assoc, Int.mul_right_comm c.num (↑a.den) (↑d.den),
          Int.mul_assoc]
    rw [r1, r2]
  have e2 : (b.num * ↑d.den + d.num * ↑b.den) * (↑a.den * ↑c.den) =
            b.num * ↑a.den * (↑c.den * ↑d.den) + d.num * ↑c.den * (↑a.den * ↑b.den) := by
    rw [Int.add_mul]
    have r1 : b.num * ↑d.den * (↑a.den * ↑c.den) = b.num * ↑a.den * (↑c.den * ↑d.den) := by
      rw [← Int.mul_assoc, Int.mul_right_comm b.num (↑d.den) (↑a.den), Int.mul_assoc,
          Int.mul_comm (↑d.den) (↑c.den)]
    have r2 : d.num * ↑b.den * (↑a.den * ↑c.den) = d.num * ↑c.den * (↑a.den * ↑b.den) := by
      rw [Int.mul_comm (↑a.den) (↑c.den), ← Int.mul_assoc, Int.mul_right_comm d.num (↑b.den) (↑c.den),
          Int.mul_assoc, Int.mul_comm (↑b.den) (↑a.den)]
    rw [r1, r2]
  rw [e1, e2]
  exact Int.add_le_add m1 m2

theorem add_lt_add_of_le_of_lt {a b c d : QRat} (h1 : a ≤q b) (h2 : c <q d) :
    (a +q c) <q (b +q d) := by
  unfold le lt add at *
  simp only [Int.natCast_mul]
  have ha := den_int_pos a; have hb := den_int_pos b
  have hc := den_int_pos c; have hd := den_int_pos d
  have m1 : a.num * ↑b.den * (↑c.den * ↑d.den) ≤ b.num * ↑a.den * (↑c.den * ↑d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (by omega))
  have m2 : c.num * ↑d.den * (↑a.den * ↑b.den) < d.num * ↑c.den * (↑a.den * ↑b.den) :=
    Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos ha hb)
  have e1 : (a.num * ↑c.den + c.num * ↑a.den) * (↑b.den * ↑d.den) =
            a.num * ↑b.den * (↑c.den * ↑d.den) + c.num * ↑d.den * (↑a.den * ↑b.den) := by
    rw [Int.add_mul]
    have r1 : a.num * ↑c.den * (↑b.den * ↑d.den) = a.num * ↑b.den * (↑c.den * ↑d.den) := by
      rw [← Int.mul_assoc, Int.mul_right_comm a.num (↑c.den) (↑b.den), Int.mul_assoc]
    have r2 : c.num * ↑a.den * (↑b.den * ↑d.den) = c.num * ↑d.den * (↑a.den * ↑b.den) := by
      rw [Int.mul_comm (↑b.den) (↑d.den), ← Int.mul_assoc, Int.mul_right_comm c.num (↑a.den) (↑d.den),
          Int.mul_assoc]
    rw [r1, r2]
  have e2 : (b.num * ↑d.den + d.num * ↑b.den) * (↑a.den * ↑c.den) =
            b.num * ↑a.den * (↑c.den * ↑d.den) + d.num * ↑c.den * (↑a.den * ↑b.den) := by
    rw [Int.add_mul]
    have r1 : b.num * ↑d.den * (↑a.den * ↑c.den) = b.num * ↑a.den * (↑c.den * ↑d.den) := by
      rw [← Int.mul_assoc, Int.mul_right_comm b.num (↑d.den) (↑a.den), Int.mul_assoc,
          Int.mul_comm (↑d.den) (↑c.den)]
    have r2 : d.num * ↑b.den * (↑a.den * ↑c.den) = d.num * ↑c.den * (↑a.den * ↑b.den) := by
      rw [Int.mul_comm (↑a.den) (↑c.den), ← Int.mul_assoc, Int.mul_right_comm d.num (↑b.den) (↑c.den),
          Int.mul_assoc, Int.mul_comm (↑b.den) (↑a.den)]
    rw [r1, r2]
  rw [e1, e2]
  omega

theorem mul_le_mul_of_nonneg_left {w a b : QRat} (hw : zero ≤q w) (hab : a ≤q b) :
    (w *q a) ≤q (w *q b) := by
  unfold le mul zero ofInt at *
  simp only [Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.mul_one] at *
  have hw' : 0 ≤ w.num := hw
  have hwd : (0 : Int) < ↑w.den := den_int_pos w
  have m : w.num * (a.num * ↑b.den) ≤ w.num * (b.num * ↑a.den) :=
    Int.mul_le_mul_of_nonneg_left hab hw'
  have m2 : w.num * (a.num * ↑b.den) * ↑w.den ≤ w.num * (b.num * ↑a.den) * ↑w.den :=
    Int.mul_le_mul_of_nonneg_right m (by omega)
  have e1 : w.num * a.num * (↑w.den * ↑b.den) = w.num * (a.num * ↑b.den) * ↑w.den := by
    rw [Int.mul_comm (↑w.den) (↑b.den), ← Int.mul_assoc, Int.mul_assoc w.num]
  have e2 : w.num * b.num * (↑w.den * ↑a.den) = w.num * (b.num * ↑a.den) * ↑w.den := by
    rw [Int.mul_comm (↑w.den) (↑a.den), ← Int.mul_assoc, Int.mul_assoc w.num]
  rw [e1, e2]; exact m2

theorem mul_lt_mul_of_pos_left {w a b : QRat} (hw : zero <q w) (hab : a <q b) :
    (w *q a) <q (w *q b) := by
  unfold lt mul zero ofInt at *
  simp only [Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.mul_one] at *
  have hw' : 0 < w.num := hw
  have hwd : (0 : Int) < ↑w.den := den_int_pos w
  have m : w.num * (a.num * ↑b.den) < w.num * (b.num * ↑a.den) :=
    Int.mul_lt_mul_of_pos_left hab hw'
  have m2 : w.num * (a.num * ↑b.den) * ↑w.den < w.num * (b.num * ↑a.den) * ↑w.den :=
    Int.mul_lt_mul_of_pos_right m hwd
  have e1 : w.num * a.num * (↑w.den * ↑b.den) = w.num * (a.num * ↑b.den) * ↑w.den := by
    rw [Int.mul_comm (↑w.den) (↑b.den), ← Int.mul_assoc, Int.mul_assoc w.num]
  have e2 : w.num * b.num * (↑w.den * ↑a.den) = w.num * (b.num * ↑a.den) * ↑w.den := by
    rw [Int.mul_comm (↑w.den) (↑a.den), ← Int.mul_assoc, Int.mul_assoc w.num]
  rw [e1, e2]; exact m2

theorem sub_nonneg_of_le {a b : QRat} (h : a ≤q b) : zero ≤q (b -q a) := by
  unfold le sub add neg zero ofInt at *
  simp only [Int.natCast_one, Int.zero_mul, Int.mul_one, Int.neg_mul]
  omega

theorem sub_pos_of_lt {a b : QRat} (h : a <q b) : zero <q (b -q a) := by
  unfold lt sub add neg zero ofInt at *
  simp only [Int.natCast_one, Int.zero_mul, Int.mul_one, Int.neg_mul]
  omega

theorem neg_le_neg {a b : QRat} (h : a ≤q b) : (-q b) ≤q (-q a) := by
  unfold le neg at *; simp only [Int.neg_mul]; omega

/-- List sum of QRat values. -/
def sumList : List QRat → QRat
  | [] => zero
  | x :: xs => x +q sumList xs

theorem sumList_nonneg : ∀ (xs : List QRat), (∀ x ∈ xs, zero ≤q x) → zero ≤q sumList xs
  | [], _ => le_refl zero
  | x :: xs, h => by
    have hx : zero ≤q x := h x (by simp)
    have hxs : zero ≤q sumList xs := sumList_nonneg xs (fun y hy => h y (by simp [hy]))
    exact le_trans (le_of_eqv (eqv_symm (add_zero zero))) (add_le_add hx hxs)

theorem sumList_le_sumList : ∀ (xs ys : List QRat) (hlen : xs.length = ys.length),
    (∀ i (hi : i < xs.length), xs[i]'hi ≤q ys[i]'(by omega)) →
    sumList xs ≤q sumList ys
  | [], [], _, _ => le_refl zero
  | x :: xs, y :: ys, hlen, h => by
    have h0 : x ≤q y := h 0 (by simp)
    have hlen' : xs.length = ys.length := by simp at hlen; exact hlen
    have htail : sumList xs ≤q sumList ys :=
      sumList_le_sumList xs ys hlen' (fun i hi => by
        have := h (i + 1) (by simp; omega)
        simpa using this)
    exact add_le_add h0 htail

end QRat

open QRat

/-! ## Section 2: General Algebraic Obstruction Theorems (All Degrees d) -/

/--
  **Theorem 1 (Exact Lagrange Dual Obstruction — All Degrees d, All ε ∈ [0, 1/2)):**
  Suppose `q` satisfies the Lagrange divided-difference vanishing identity on
  `0 < 1 < k_0 < ... < k_{d-1}` with unsigned weights `w0, w1 ≥ 0` and `ws` (all ≥ 0):
    `w1 * q(1) - w0 * q(0) ≈q ∑_r (-1)^r w_{r+2} q(k_r)`.
  If `q(0) ≤ -δ`, `q(1) ≥ δ`, `-1 ≤ q(k_r) ≤ 1` for every node, and
    `∑_r w_{r+2} < δ * (w0 + w1)`,
  then `False`.
-/
theorem lagrange_dual_obstruction
    (w0 w1 delta : QRat) (ws qs : List QRat)
    (hw0 : zero ≤q w0) (hw1 : zero ≤q w1)
    (hlen : ws.length = qs.length)
    (hws_nn : ∀ i (hi : i < ws.length), zero ≤q ws[i]'hi)
    (q0 q1 : QRat)
    (hq0 : q0 ≤q (-q delta))
    (hq1 : delta ≤q q1)
    (hqs_bnd : ∀ i (hi : i < qs.length), (-q one) ≤q qs[i]'hi ∧ qs[i]'hi ≤q one)
    (h_ident : (w1 *q q1 -q w0 *q q0) ≈q
      sumList (List.ofFn (fun (i : Fin ws.length) =>
        let w := ws[i.val]'i.isLt
        let q := qs[i.val]'(by omega)
        if i.val % 2 = 0 then w *q q else (-q (w *q q)))))
    (h_dual : sumList ws <q delta *q (w0 +q w1)) :
    False := by
  have h1 : w1 *q delta ≤q w1 *q q1 := mul_le_mul_of_nonneg_left hw1 hq1
  have h2 : w0 *q delta ≤q (-q (w0 *q q0)) := by
    have hq0' : delta ≤q (-q q0) := by
      have := neg_le_neg hq0
      unfold le neg at *; simp only [Int.neg_neg] at *; exact this
    have := mul_le_mul_of_nonneg_left hw0 hq0'
    exact le_trans this (le_of_eqv (mul_neg w0 q0))
  have hlhs_add : (w1 *q delta +q w0 *q delta) ≤q (w1 *q q1 -q w0 *q q0) :=
    add_le_add h1 h2
  have hlhs_eq : (delta *q (w0 +q w1)) ≈q (w1 *q delta +q w0 *q delta) :=
    eqv_trans (mul_add delta w0 w1)
      (eqv_trans (add_comm _ _) (add_congr (mul_comm delta w1) (mul_comm delta w0)))
  have hlhs : delta *q (w0 +q w1) ≤q (w1 *q q1 -q w0 *q q0) :=
    le_trans (le_of_eqv hlhs_eq) hlhs_add
  let signedList : List QRat := List.ofFn (fun (i : Fin ws.length) =>
    let w := ws[i.val]'i.isLt
    let q := qs[i.val]'(by omega)
    if i.val % 2 = 0 then w *q q else (-q (w *q q)))
  have hrhs : sumList signedList ≤q sumList ws :=
    sumList_le_sumList signedList ws (by simp [signedList]) (fun i hi => by
      have hi' : i < ws.length := by simpa [signedList] using hi
      have hwi : zero ≤q ws[i]'hi' := hws_nn i hi'
      have hqi := hqs_bnd i (by omega)
      simp only [signedList, List.getElem_ofFn]
      split
      · exact le_trans (mul_le_mul_of_nonneg_left hwi hqi.2) (le_of_eqv (mul_one _))
      · have hnegq : (-q qs[i]'(by omega)) ≤q one := by
          have := neg_le_neg hqi.1
          unfold le neg at *; simp only [Int.neg_neg] at *; exact this
        have hmul := mul_le_mul_of_nonneg_left hwi hnegq
        exact le_trans (le_of_eqv (eqv_symm (mul_neg _ _)))
          (le_trans hmul (le_of_eqv (mul_one _))))
  have hchain : delta *q (w0 +q w1) ≤q sumList ws :=
    le_trans hlhs (le_trans (le_of_eqv h_ident) hrhs)
  exact lt_irrefl _ (lt_of_le_of_lt hchain h_dual)

/--
  **Theorem 2 (Pure-Algebraic Zero-IVT Sign-Alternation Witness Contradiction — All Degrees d):**
  Zero IVT, zero Real, zero Classical.choice!
-/
theorem witness_alternation_contradiction
    (w0 w1 delta : QRat) (ws Wks qks : List QRat)
    (hw0 : zero ≤q w0) (hw1 : zero <q w1)
    (hlenW : ws.length = Wks.length) (hlenq : ws.length = qks.length)
    (hws_nn : ∀ i (hi : i < ws.length), zero ≤q ws[i]'hi)
    (W0 W1 q0 q1 : QRat)
    (h0_W : (-q delta) ≤q W0) (h0_q : q0 ≤q (-q delta))
    (h1_W : W1 <q delta) (h1_q : delta ≤q q1)
    (h_alt : ∀ i (hi : i < ws.length),
      if i % 2 = 0 then
        one ≤q Wks[i]'(by omega) ∧ qks[i]'(by omega) ≤q one
      else
        Wks[i]'(by omega) ≤q (-q one) ∧ (-q one) ≤q qks[i]'(by omega))
    (h_vanish :
      ((w0 *q (W0 -q q0) +q w1 *q (q1 -q W1)) +q
        sumList (List.ofFn (fun (i : Fin ws.length) =>
          let w := ws[i.val]'i.isLt
          let Wk := Wks[i.val]'(by omega)
          let qk := qks[i.val]'(by omega)
          if i.val % 2 = 0 then w *q (Wk -q qk) else w *q (qk -q Wk)))) ≈q zero) :
    False := by
  have hr0 : zero ≤q (W0 -q q0) := sub_nonneg_of_le (le_trans h0_q h0_W)
  have ht0 : zero ≤q w0 *q (W0 -q q0) :=
    le_trans (le_of_eqv (eqv_symm (mul_zero w0))) (mul_le_mul_of_nonneg_left hw0 hr0)
  have hr1 : zero <q (q1 -q W1) := sub_pos_of_lt (lt_of_lt_of_le h1_W h1_q)
  have ht1 : zero <q w1 *q (q1 -q W1) :=
    lt_of_le_of_lt (le_of_eqv (eqv_symm (mul_zero w1))) (mul_lt_mul_of_pos_left hw1 hr1)
  have hhead : zero <q (w0 *q (W0 -q q0) +q w1 *q (q1 -q W1)) :=
    lt_of_le_of_lt (le_of_eqv (eqv_symm (add_zero zero))) (add_lt_add_of_le_of_lt ht0 ht1)
  let tailList := List.ofFn (fun (i : Fin ws.length) =>
    let w := ws[i.val]'i.isLt
    let Wk := Wks[i.val]'(by omega)
    let qk := qks[i.val]'(by omega)
    if i.val % 2 = 0 then w *q (Wk -q qk) else w *q (qk -q Wk))
  have htail : zero ≤q sumList tailList := by
    apply sumList_nonneg
    intro x hx
    simp only [tailList, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    have hwi : zero ≤q ws[i.val]'i.isLt := hws_nn i.val i.isLt
    have hai := h_alt i.val i.isLt
    split at hai
    · rename_i hev
      simp only [hev, ↓reduceIte]
      have hdiff : zero ≤q (Wks[i.val]'(by omega) -q qks[i.val]'(by omega)) :=
        sub_nonneg_of_le (le_trans hai.2 hai.1)
      exact le_trans (le_of_eqv (eqv_symm (mul_zero _))) (mul_le_mul_of_nonneg_left hwi hdiff)
    · rename_i hodd
      simp only [hodd, ↓reduceIte]
      have hdiff : zero ≤q (qks[i.val]'(by omega) -q Wks[i.val]'(by omega)) :=
        sub_nonneg_of_le (le_trans hai.1 hai.2)
      exact le_trans (le_of_eqv (eqv_symm (mul_zero _))) (mul_le_mul_of_nonneg_left hwi hdiff)
  have htot : zero <q ((w0 *q (W0 -q q0) +q w1 *q (q1 -q W1)) +q sumList tailList) := by
    have h1 := add_lt_add_of_le_of_lt htail hhead
    have h2 : (sumList tailList +q (w0 *q (W0 -q q0) +q w1 *q (q1 -q W1))) ≈q
              ((w0 *q (W0 -q q0) +q w1 *q (q1 -q W1)) +q sumList tailList) := add_comm _ _
    exact lt_of_le_of_lt (le_of_eqv (eqv_symm (add_zero zero)))
      (lt_of_lt_of_le h1 (le_of_eqv h2))
  exact not_lt_of_eqv (eqv_symm h_vanish) htot

/-! ## Section 3: Computable Exact-Integer Lagrange Dual & Primal Certificate Checkers -/

def nodalDerivProd (ks : List Nat) (k : Nat) : Nat :=
  ks.foldl (fun acc x => if x == k then acc else acc * (if k ≥ x then k - x else x - k)) 1

def listProdNat (ks : List Nat) : Nat :=
  ks.foldl (fun acc x => acc * x) 1

def listStrictlyIncFrom2 : List Nat → Bool
  | [] => false
  | [k] => k ≥ 2
  | k1 :: k2 :: rest => (k1 ≥ 2) && (k1 < k2) && listStrictlyIncFrom2 (k2 :: rest)

def listMaxBound (ks : List Nat) (N : Nat) : Bool :=
  ks.all (fun k => k ≤ N)

def addFracNat (a b : Nat × Nat) : Nat × Nat :=
  let (n1, d1) := a
  let (n2, d2) := b
  let g := Nat.gcd d1 d2
  let d1' := d1 / g
  let d2' := d2 / g
  let num := n1 * d2' + n2 * d1'
  let den := d1' * d2
  let g2 := Nat.gcd num den
  (num / g2, den / g2)

def lagrangeSumFrac (ks : List Nat) : Nat × Nat :=
  ks.foldl (fun acc k =>
    let d := k * (k - 1) * nodalDerivProd ks k
    addFracNat acc (1, d)) (0, 1)

def checkLagrangeCert (d N deltaNum deltaDen : Nat) (ks : List Nat) : Bool :=
  (ks.length == d) &&
  listStrictlyIncFrom2 ks &&
  listMaxBound ks N &&
  let P0 := listProdNat ks
  let P1 := listProdNat (ks.map (fun k => k - 1))
  let (lhsN, lhsD) := lagrangeSumFrac ks
  let (rhsBaseN, rhsBaseD) := addFracNat (1, P0) (1, P1)
  lhsN * deltaDen * rhsBaseD < deltaNum * rhsBaseN * lhsD

def intDivNat (z : Int) (g : Nat) : Int :=
  match z with
  | Int.ofNat n => Int.ofNat (n / g)
  | Int.negSucc n => -Int.ofNat ((n + 1) / g)

def intNonnegBool : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLeNatBool (z : Int) (m : Nat) : Bool :=
  match z with
  | Int.ofNat n => Nat.ble n m
  | Int.negSucc _ => true

def qAdd (a b : Int × Nat) : Int × Nat :=
  let (n1, d1) := a; let (n2, d2) := b
  let g := Nat.gcd d1 d2
  let num := n1 * ((d2 / g) : Int) + n2 * ((d1 / g) : Int)
  let den := (d1 / g) * d2
  let g2 := Nat.gcd num.natAbs den
  (intDivNat num g2, den / g2)

def qSub (a b : Int × Nat) : Int × Nat := qAdd a (-b.1, b.2)

def qMul (a b : Int × Nat) : Int × Nat :=
  let num := a.1 * b.1
  let den := a.2 * b.2
  let g := Nat.gcd num.natAbs den
  (intDivNat num g, den / g)

def evalChebRat (coeffs : List (Int × Nat)) (nOpt k : Nat) : Int × Nat :=
  let uk : Int × Nat := (2 * (k : Int) - (nOpt : Int), nOpt)
  let twoUk : Int × Nat := qMul (2, 1) uk
  match coeffs with
  | [] => (0, 1)
  | c0 :: rest =>
    let (b1, b2) := rest.reverse.foldl (fun (b1, b2) cj =>
      let b0 := qSub (qAdd cj (qMul twoUk b1)) b2
      (b0, b1)) ((0, 1), (0, 1))
    qSub (qAdd c0 (qMul uk b1)) b2

def checkPrimalTail (coeffs : List (Int × Nat)) (nOpt : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok := if Nat.blt k 2 then true else
      let pk := evalChebRat coeffs nOpt k
      intNonnegBool pk.1 && intLeNatBool pk.1 pk.2
    ok && checkPrimalTail coeffs nOpt k

def checkPrimalEps0 (d nOpt : Nat) (coeffs : List (Int × Nat)) : Bool :=
  Nat.beq coeffs.length (d + 1) &&
  (match (evalChebRat coeffs nOpt 0).1 with | Int.ofNat 0 => true | _ => false) &&
  (let p1 := evalChebRat coeffs nOpt 1; match p1.1 with | Int.ofNat n => Nat.beq n p1.2 | _ => false) &&
  checkPrimalTail coeffs nOpt (nOpt + 1)

end LemniscateBsDeg
