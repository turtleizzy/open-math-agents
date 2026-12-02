import CurveSpecialization

/-! A kernel-computable coprimality test for the finite-field fibers used to
check the elimination polynomials. Coefficients are in ascending order.
Each reduction is a polynomial linear combination of its two inputs. -/

namespace ThreeCubesResearch.PolynomialFiberCheck

open Polynomial

variable {K : Type*} [Field K]

noncomputable def asPoly : List K → K[X]
  | [] => 0
  | c::p => C c + X*asPoly p

def plus : List K → List K → List K
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => (a+b)::plus p q

def times (c : K) (p : List K) := p.map (c*·)

def shift : ℕ → List K → List K
  | 0,p => p
  | k+1,p => 0::shift k p

def multiply : List K → List K → List K
  | [],_ => []
  | a::p,q => plus (times a q) (0::multiply p q)

def trim [DecidableEq K] : List K → List K
  | [] => []
  | a::p =>
    match trim p with
    | [] => if a=0 then [] else [a]
    | b::q => a::b::q

theorem asPoly_plus (p q : List K) : asPoly (plus p q) = asPoly p + asPoly q := by
  induction p generalizing q with
  | nil => simp [plus,asPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,asPoly]
    | cons b q => simp [plus,asPoly,ih]; ring

theorem asPoly_times (a : K) (p : List K) : asPoly (times a p)=C a*asPoly p := by
  induction p with
  | nil => simp [times,asPoly]
  | cons c p ih =>
    change C (a*c)+X*asPoly (times a p)=C a*(C c+X*asPoly p)
    rw [ih,map_mul]; ring

theorem asPoly_shift (k : ℕ) (p : List K) : asPoly (shift k p)=X^k*asPoly p := by
  induction k with
  | zero => simp [shift]
  | succ k ih => simp [shift,asPoly,ih,pow_succ]; ring

theorem asPoly_multiply (p q : List K) : asPoly (multiply p q)=asPoly p*asPoly q := by
  induction p with
  | nil => simp [multiply,asPoly]
  | cons a p ih =>
    simp [multiply,asPoly_plus,asPoly_times,asPoly,ih]
    ring

theorem asPoly_trim [DecidableEq K] (p : List K) : asPoly (trim p)=asPoly p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [trim]
    split <;> rename_i e
    · rw [e] at ih
      have hz : asPoly p=0 := ih.symm
      split <;> simp_all only [asPoly,map_zero,mul_zero,add_zero]
    · simp [asPoly] at ih ⊢
      rw [e] at ih
      simpa [asPoly] using ih

def remainderStep [DecidableEq K] (p q : List K) :=
  trim (plus (times (q.getLastD 0) p)
    (times (-p.getLastD 0) (shift (p.length-q.length) q)))

private theorem dvd_step [DecidableEq K] {d : K[X]} {p q : List K}
    (hp : d ∣ asPoly p) (hq : d ∣ asPoly q) : d ∣ asPoly (remainderStep p q) := by
  rw [remainderStep,asPoly_trim,asPoly_plus,asPoly_times,asPoly_times,asPoly_shift]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq _) _)

def check [DecidableEq K] : ℕ → List K → List K → Bool
  | 0,_,_ => false
  | n+1,p,q =>
    match q with
    | [] => match p with
      | [a] => decide (a≠0)
      | _ => false
    | _::_ =>
      if p.length < q.length then check n q p
      else check n q (remainderStep p q)

private theorem unit_of_check [DecidableEq K] (fuel : ℕ) (p q : List K)
    (hc : check fuel p q=true) {d : K[X]} (hp : d ∣ asPoly p) (hq : d ∣ asPoly q) : IsUnit d := by
  induction fuel generalizing p q with
  | zero => simp [check] at hc
  | succ n ih =>
    cases q with
    | nil =>
      cases p with
      | nil => simp [check] at hc
      | cons a p =>
        cases p with
        | nil =>
          simp [check] at hc
          have hu : IsUnit (asPoly [a]) := by simpa [asPoly] using (isUnit_iff_ne_zero.2 hc).map C
          exact isUnit_of_dvd_unit hp hu
        | cons b p => simp [check] at hc
    | cons b q =>
      rw [check] at hc
      split at hc
      · exact ih _ _ hc hq hp
      · exact ih _ _ hc hq (dvd_step hp hq)

theorem coprime_of_check [DecidableEq K] (fuel : ℕ) (p q : List K)
    (hc : check fuel p q=true) : IsCoprime (asPoly p) (asPoly q) := by
  exact (show IsRelPrime (asPoly p) (asPoly q) from
    fun d hd he => unit_of_check fuel p q hc hd he).isCoprime

theorem coeff_asPoly (p : List K) (i : ℕ) : (asPoly p).coeff i = p[i]?.getD 0 := by
  induction p generalizing i with
  | nil => simp [asPoly]
  | cons a p ih => cases i <;> simp [asPoly,coeff_X_mul,ih]

end ThreeCubesResearch.PolynomialFiberCheck
