import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! Fourier inversion for the one-, two- and three-cube counts. -/
namespace ThreeCubesResearch.SplitPrimeFourier
open scoped BigOperators
open ZMod AddChar

def pointCount {ι : Type*} [Fintype ι] {p : ℕ} (f : ι → ZMod p) (s : ZMod p) : ℕ :=
  ∑ x, if f x=s then 1 else 0

noncomputable def spectrum {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p]
    (f : ι → ZMod p) (t : ZMod p) : ℂ := ∑ x, stdAddChar (t*f x)
noncomputable def S (p : ℕ) [NeZero p] (t : ZMod p) : ℂ :=
  spectrum (fun x : ZMod p => x^3) t
def roots (p : ℕ) [NeZero p] (s : ZMod p) := pointCount (fun x : ZMod p => x^3) s
def pairZero (p : ℕ) [NeZero p] :=
  pointCount (fun v : ZMod p × ZMod p => v.1^3+v.2^3) 0
def triple (p : ℕ) [NeZero p] (s : ZMod p) :=
  pointCount (fun w : (ZMod p × ZMod p) × ZMod p => w.1.1^3+w.1.2^3+w.2^3) s

theorem orth {p : ℕ} [NeZero p] (a : ZMod p) :
    (∑ t : ZMod p,stdAddChar (t*a)) = if a=0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · simpa only [AddChar.mulShift_apply,mul_comm _ a] using sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

theorem inversion {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p] (f : ι → ZMod p) (s : ZMod p) :
    (∑ t : ZMod p,spectrum f t * stdAddChar (-(t*s))) = (p:ℂ)*pointCount f s := by
  have term (x : ι) (t : ZMod p) :
      stdAddChar (t*f x)*stdAddChar (-(t*s))=stdAddChar (t*(f x-s)) := by
    rw [←map_add_eq_mul]; congr 1; ring
  simp only [spectrum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [term,orth,sub_eq_zero]
  unfold pointCount
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem spectrum_prod {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ} [NeZero p]
    (f : ι → ZMod p) (g : κ → ZMod p) (t : ZMod p) :
    spectrum (fun x : ι×κ => f x.1+g x.2) t=spectrum f t*spectrum g t := by
  simp only [spectrum,Fintype.sum_prod_type,mul_add,map_add_eq_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem first {p : ℕ} [Fact p.Prime] : (∑ t : ZMod p,S p t)=(p:ℂ) := by
  have H := inversion (fun x : ZMod p => x^3) 0
  simpa [S,pointCount] using H

theorem second (p : ℕ) [NeZero p] :
    (∑ t : ZMod p,(S p t)^2)=(p:ℂ)*(pairZero p:ℂ) := by
  have E (t : ZMod p) : spectrum (fun v : ZMod p × ZMod p => v.1^3+v.2^3) t=(S p t)^2 := by
    exact (spectrum_prod (fun x : ZMod p => x^3) (fun x : ZMod p => x^3) t).trans (pow_two _).symm
  have H := inversion (fun v : ZMod p × ZMod p => v.1^3+v.2^3) 0
  simpa [E,pairZero] using H

theorem invert_one (p : ℕ) [NeZero p] (s : ZMod p) :
    (∑ t : ZMod p,S p t*stdAddChar (-(t*s)))=(p:ℂ)*(roots p s:ℂ) :=
  inversion (fun x : ZMod p => x^3) s

theorem invert_three (p : ℕ) [NeZero p] (s : ZMod p) :
    (∑ t : ZMod p,(S p t)^3*stdAddChar (-(t*s)))=(p:ℂ)*(triple p s:ℂ) := by
  have E (t : ZMod p) : spectrum (fun w : (ZMod p × ZMod p) × ZMod p =>
      w.1.1^3+w.1.2^3+w.2^3) t=(S p t)^3 := by
    rw [spectrum_prod (fun v : ZMod p × ZMod p => v.1^3+v.2^3) (fun x : ZMod p => x^3),
      spectrum_prod (fun x : ZMod p => x^3) (fun x : ZMod p => x^3)]
    change S p t*S p t*S p t=(S p t)^3
    ring
  simp_rw [←E]
  exact inversion _ s

theorem S_zero (p : ℕ) [NeZero p] : S p 0=(p:ℂ) := by simp [S,spectrum]

theorem S_cube_unit {p : ℕ} [NeZero p] (t : ZMod p) (u : (ZMod p)ˣ) :
    S p (t*(u:ZMod p)^3)=S p t := by
  let E := u.mulLeft
  have s := Equiv.sum_comp E (fun x : ZMod p => stdAddChar (t*x^3))
  refine Eq.trans ?_ s
  apply Finset.sum_congr rfl
  intro x _
  change stdAddChar ((t*(u:ZMod p)^3)*x^3)=stdAddChar (t*((u:ZMod p)*x)^3)
  rw [mul_pow,mul_assoc]

theorem S_real (p : ℕ) [NeZero p] (t : ZMod p) : (S p t).im=0 := by
  have eq : (starRingEnd ℂ) (S p t)=S p t := by
    have ch : 0<ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos p
    unfold S spectrum
    rw [map_sum]
    have e (x : ZMod p) : (starRingEnd ℂ) (stdAddChar (t*x^3))=stdAddChar (t*(-x)^3) := by
      rw [AddChar.starComp_apply ch,AddChar.inv_apply',←AddChar.map_neg_eq_inv]; congr 1; ring
    simp_rw [e]
    exact Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => stdAddChar (t*x^3))
  have H := congrArg Complex.im eq
  simp at H
  linarith

#print axioms orth
#print axioms inversion
#print axioms spectrum_prod
#print axioms first
#print axioms second
#print axioms invert_one
#print axioms invert_three
#print axioms S_zero
#print axioms S_cube_unit
#print axioms S_real
end ThreeCubesResearch.SplitPrimeFourier
