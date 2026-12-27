import Dec27CRFermat
import Dec27CRShape

/-! The direction of the nonzero coefficient vectors is constant along
negative faces. A zero face with distinct endpoint directions forces a
tangent relation in just one orientation. -/

namespace ThreeCubesResearch.CubicReturn
open Polynomial

variable {K : Type*} [Field K]

abbrev V (K : Type*) := Fin 3 → K

def form {R : Type*} [CommRing R] (A : V R) := A 0^3 + A 1^3 + A 2^3

def polar (u v : V K) := (u 0)^2 * v 0 + (u 1)^2 * v 1 + (u 2)^2 * v 2

def Ray (u v : V K) : Prop := ∃ c : K, c≠0 ∧ ∀ i, u i = c * v i

variable {u v w : V K}

theorem Ray.refl (u : V K) : Ray u u := ⟨1,one_ne_zero,fun _ => by simp⟩

theorem Ray.symm (h : Ray u v) : Ray v u := by
  obtain ⟨c,hc,p⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,fun i => by rw [p i,inv_mul_cancel_left₀ hc]⟩

theorem Ray.trans (h : Ray u v) (g : Ray v w) : Ray u w := by
  obtain ⟨c,hc,p⟩ := h
  obtain ⟨d,hd,q⟩ := g
  exact ⟨c*d,mul_ne_zero hc hd,fun i => by rw [p i,q i,mul_assoc]⟩

theorem rayOfDet (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ i j, u i * v j = v i * u j) : Ray u v := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! e
    exact hv (funext e)
  have e : ∀ i, u i = (u j / v j) * v i := by
    intro i
    rw [div_mul_eq_mul_div,eq_div_iff hj,h i j,mul_comm]
  refine ⟨u j/v j,?_,e⟩
  intro z
  exact hu (funext fun i => (e i).trans (by rw [z,zero_mul];rfl))

theorem rayOfForm {P : V (Polynomial K)} {i j : ℕ}
    (ch : (3:K) ≠ 0) (h : form P=0)
    (hu : u≠0) (hv : v≠0)
    (ei : ∀ a, (P a).coeff i = u a)
    (ej : ∀ a, (P a).coeff j = v a) : Ray u v := by
  apply rayOfDet hu hv
  intro a b
  rw [←ei,←ej,←ej,←ei]
  unfold form at h
  have l := face_pair ch h i j
  have r := face_pair (A:=P 0) (B:=P 2) (C₀:=P 1) ch (by linear_combination h) i j
  have t := face_pair (A:=P 1) (B:=P 2) (C₀:=P 0) ch (by linear_combination h) i j
  fin_cases a <;> fin_cases b
  · ring
  · exact l
  · exact r
  · exact (mul_comm _ _).trans (l.symm.trans (mul_comm _ _))
  · ring
  · exact t
  · exact (mul_comm _ _).trans (r.symm.trans (mul_comm _ _))
  · exact (mul_comm _ _).trans (t.symm.trans (mul_comm _ _))
  · ring

theorem Ray.polar_iff {w' : V K} (h : Ray u w) (g : Ray v w') :
    polar u v=0 ↔ polar w w'=0 := by
  obtain ⟨c,hc,p⟩ := h
  obtain ⟨d,hd,q⟩ := g
  have hh : polar u v=c^2*d*polar w w' := by
    unfold polar
    simp only [p,q]
    ring
  rw [hh,mul_eq_zero,or_iff_right (mul_ne_zero (pow_ne_zero 2 hc) hd)]

def Separate (u v : V K) : Prop :=
  ¬(polar u v = 0 ↔ polar v u = 0)

#print axioms rayOfForm
end ThreeCubesResearch.CubicReturn
