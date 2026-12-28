import Dec27GEShiftRows
import Dec27GEShiftFinite

/-! Lifting with z constrained to be an integral multiple of the signed trace. -/
namespace ThreeCubesResearch.GURec.State.Shift
open Polynomial PairSumFibers

def Near (q : ℕ) [Fact q.Prime] (n u : ℤ) : Prop :=
  ∃ (d : ℤ) (y : ℤ_[q]), (u+y+((d*u:ℤ):ℤ_[q]))^3+y^3+((d*u:ℤ):ℤ_[q])^3=(n:ℤ_[q])

variable {q : ℕ} [Fact q.Prime] {n u p Z : ℤ}

theorem simple (d : ℤ) (y : ZMod q)
    (eq : ((u:ZMod q)+y+((d*u:ℤ):ZMod q))^3+y^3+((d*u:ℤ):ZMod q)^3=n)
    (ne : 3*(((u:ZMod q)+y+((d*u:ℤ):ZMod q))^2+y^2)≠0) :
    Near q n u := by
  let z := d*u
  let F : ℤ[X] := (C u+X+C z)^3+X^3+C (z^3)-C n
  have e : F.eval (y.val:ℤ)=(u+(y.val:ℤ)+z)^3+(y.val:ℤ)^3+z^3-n := by simp [F]
  have v : F.derivative.eval (y.val:ℤ)=3*((u+(y.val:ℤ)+z)^2+(y.val:ℤ)^2) := by
    simp [F,derivative_pow]
    ring
  obtain ⟨w,h,_⟩ := hensel_simple (p:=q) F y.val
    (by rw [e]; push_cast;rw [ZMod.natCast_zmod_val]; exact sub_eq_zero.mpr eq)
    (by rw [v]; push_cast;rw [ZMod.natCast_zmod_val]; exact ne)
  exact ⟨d,w,sub_eq_zero.mp (by simpa [F,z] using h)⟩

theorem wild (d y B : ℤ)
    (eq : (q:ℤ)^2 ∣ (u+y+d*u)^3+y^3+(d*u)^3-n)
    (e : 3*((u+y+d*u)^2+y^2)=q*B)
    (b : (B:ZMod q)≠0)
    (c : ((3*(u+y+d*u+y):ℤ):ZMod q)=0) :
    Near q n u := by
  obtain ⟨A,hA⟩ := eq
  let D := 3*(u+y+d*u+y)
  let F : ℤ[X] := C A+C B*X+C D*X^2+C (2*(q:ℤ))*X^3
  let a : ZMod q := -A/B
  have ab : (A:ZMod q)+B*a=0 := by
    rw [show (B:ZMod q)*a= -A from mul_div_cancel₀ _ b]
    ring
  have d0 : (D:ZMod q)=0 := c
  have e0 : F.eval (a.val:ℤ)=A+B*(a.val:ℤ)+D*(a.val:ℤ)^2+2*q*(a.val:ℤ)^3 := by simp [F]
  have e1 : F.derivative.eval (a.val:ℤ)=B+D*(2*(a.val:ℤ))+2*q*(3*(a.val:ℤ)^2) := by
    simp [F,derivative_pow]
  obtain ⟨w,h,_⟩ := hensel_simple (p:=q) F a.val
    (by rw [e0];push_cast;simp [d0,ab])
    (by rw [e1];push_cast;simp [d0,b])
  have hw : (A:ℤ_[q])+B*w+D*w^2+2*q*w^3=0 := by simpa [F,map_ofNat] using h
  have a' : ((u:ℤ_[q])+y+d*u)^3+y^3+(d*(u:ℤ_[q]))^3-n=q^2*(A:ℤ_[q]) := by
    exact_mod_cast hA
  have b' : 3*(((u:ℤ_[q])+y+d*u)^2+(y:ℤ_[q])^2)=q*(B:ℤ_[q]) := by exact_mod_cast e
  refine ⟨d,y+q*w,?_⟩
  unfold D at hw
  push_cast at hw a' ⊢
  linear_combination (q:ℤ_[q])^2*hw+a'+q*w*b'

theorem good_prime (hq : 5≤q) (level : n=u^3+2*p^3-3*u*p*Z) (cp : IsCoprime u p) :
    Near q n u := by
  have n3 : (3:ZMod q)≠0 := by
    simpa using (show ((3:ℕ):ZMod q)≠0 from
      fun e => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 3 q).mp e))
  by_cases hu : (u:ZMod q)=0
  · obtain ⟨i,j,e⟩ := cp
    have x := congrArg (fun z : ℤ => (z:ZMod q)) level
    have y := congrArg (fun z : ℤ => (z:ZMod q)) e
    push_cast at x y
    rw [hu] at x y
    have hp : (p:ZMod q)≠0 := by
      intro z
      simp [z] at y
    have n2 : (2:ZMod q)≠0 := by
      simpa using (show ((2:ℕ):ZMod q)≠0 from
        fun e => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 2 q).mp e))
    apply simple 0 (p:ZMod q)
    · rw [hu,zero_mul,Int.cast_zero]
      linear_combination -x
    · rw [hu,zero_mul,Int.cast_zero]
      convert mul_ne_zero n3 (mul_ne_zero n2 (pow_ne_zero 2 hp)) using 1
      ring
  obtain ⟨y,z,h,e⟩ := plane hq n u hu
  let d : ℤ := (z/u).val
  have ez : ((d*u:ℤ):ZMod q)=z := by
    simp [d,div_mul_cancel₀ _ hu]
  exact simple d y (by rw [ez];exact h) (by rw [ez]; exact mul_ne_zero n3 e)

#print axioms wild
#print axioms good_prime
end ThreeCubesResearch.GURec.State.Shift
