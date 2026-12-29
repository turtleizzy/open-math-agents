import Dec29ICNTrace

/-! Finite control of the signed starts in characteristic three. -/
namespace ThreeCubesResearch.ICN
abbrev F := ZMod 3
abbrev State := F × F × F

def turn (s : State) : State :=
  let u := s.1*s.2.2-s.2.1^2
  (u,s.1,u*s.2.2-s.1^2*s.2.1)

def mark : ℕ → F → F → State
  | 0,p,h => (p,p*h,p+p*h+p^2*h)
  | n+1,p,h => turn (mark n (p*h) (p*h^2))

def dry : ℕ → F × F
  | 0 => (1,-1)
  | n+1 => ((dry n).1*(dry n).2,(dry n).1)

theorem dry_period (n : ℕ) : dry (n+3)=dry n := by
  induction n with
  | zero => decide
  | succ k ih => rw [show k.succ+3=(k+3).succ by omega,dry,ih,←dry]

theorem dry_unit (n : ℕ) : (dry n).1 ^ 2 = 1 ∧ (dry n).2 ^ 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [dry, mul_pow, ih.1, ih.2, one_mul, and_self]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem mark_period (n : ℕ) (p h : F) (ep : p≠0) (eh : h≠0) :
    mark (n+24) p h=mark n p h := by
  induction n generalizing p h with
  | zero =>
    exact (show ∀ p h : F, p≠0 → h≠0 → mark 24 p h=mark 0 p h by decide +kernel) p h ep eh
  | succ k ih =>
    rw [show k.succ+24=(k+24).succ by omega,mark,ih _ _ (mul_ne_zero ep eh)
      (mul_ne_zero ep (pow_ne_zero _ eh)),←mark]

theorem plus_hit (n : ℕ) : mark (24*n) 1 1=(1,1,0) := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.mul_succ,mark_period _ _ _ one_ne_zero one_ne_zero,ih]

theorem minus_hit (n : ℕ) : mark (24*n+12) (-1) 1=(1,1,0) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [show 24*k.succ+12=24*k+12+24 by omega,mark_period _ _ _ (by decide) one_ne_zero,ih]

theorem dry_hit (n : ℕ) : dry (3*n+1)=(-1,1) := by
  induction n with
  | zero => decide
  | succ k ih => rw [show 3*k.succ+1=3*k+1+3 by omega,dry_period,ih]

def state (p h a b r : ℤ) : State := ((p:F)*a,(p:F)*h*b,(p:F)*r)

theorem state_update {p h a x y r s : ℤ} (hp : (p:F)≠0) (hh : (h:F)≠0)
    (j : p*h*h*a=x*s-y^2) (k : p*h*r=a*s-x^2*y) :
    state p h a x r = turn (state (p*h) (p*h^2) x y s) := by
  have one : ∀ u:F, u≠0 → u^2=1 := by decide
  have j' := congrArg (fun z : ℤ => (z : F)) j
  have k' := congrArg (fun z : ℤ => (z : F)) k
  push_cast at j' k'
  have hp' := one _ hp
  have hh' := one _ hh
  unfold state turn
  push_cast
  have t : (p:F)*h*(p*(h:F)^2)=(h:F) := by
    rw [hh',mul_one,show (p:F)*h*p=(p:F)^2*h by ring, hp',one_mul]
  have z : ((p:F)*h)^2=1 := one _ (mul_ne_zero hp hh)
  have f : (p:F)*a=(p*h*x:F)*(p*h*s:F) - (p*h*(p*h^2)*y:F)^2 := by
    rw [t,mul_pow,hh',one_mul,show (p*h*x:F)*(p*h*s:F)=((p:F)*h)^2*(x*s:F) by ring,z,one_mul]
    rw [←j']
    linear_combination -(p:F)*a*hh'
  simp only [←f, Prod.mk.injEq, true_and]
  rw [mul_pow,z,one_mul,t]
  linear_combination (h:F)*k'-(p:F)*r*hh'-(h:F)*a*s*hp'

#print axioms dry_unit
#print axioms plus_hit
#print axioms minus_hit
#print axioms dry_hit
#print axioms state_update

end ThreeCubesResearch.ICN
