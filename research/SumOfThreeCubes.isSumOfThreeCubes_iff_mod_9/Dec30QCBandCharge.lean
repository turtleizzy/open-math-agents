import Dec30QCBandAnchor

/-! If a short observable passes through the rational center then its size is at least linear. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def charge (D : ℤ) (A v X : Vec) := dot v A-D*dot v X

theorem as_dot (D : ℤ) (A v X : Vec) : charge D A v X=dot (A-D • X) v := by
  rw [charge,MeshContact.dot_sub,swap_dot A,swap_dot (D • X),MeshContact.dot_scale]

theorem align (u : Seven.parallel q v U) (d : r ∣ q) (e : ∀ i, (r:ℤ) ∣ U i-V i) :
    Seven.parallel r v V := by
  obtain ⟨x,w⟩ := u
  refine ⟨x,fun i => ?_⟩
  rw [show v i-x*V i^2=v i-x*U i^2+x*(U i-V i)*(U i+V i) by ring]
  exact dvd_add ((Int.ofNat_dvd.mpr d).trans (w i))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (e i) _) _)

theorem charge_zero (row : Row n T) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : Active T S) (hp : p.Prime) (dn : D ≠ 0) (ap : MeshSharp.AtPrime T p D A) :
    ∃ K : ℤ, 0 < K ∧ ∀ q v, Supported S q → v ≠ 0 → Seven.parallel q v (T q) →
      charge D A v (T q)=0 → (q:ℤ) ≤ K*sz v := by
  obtain ⟨K,k,h⟩ := anchor_cap row nc f dn (MeshSharp.cube_of_anchor ap (Rotor.see row) hp)
  obtain ⟨C,J,b⟩ := Rotor.Budget.exists s D A 1
  refine ⟨K,k,?_⟩
  intro q v g z l t
  obtain ⟨U,e⟩ := Rotor.anchor row b hp ap g.pos
  have near (i : Fin 3) := dvd_neg.mpr (e.near i)
  simp only [neg_sub] at near
  obtain ⟨x,d⟩ := align l (dvd_refl _) near
  apply bound_mod z k _ d
  apply h _ _ g
  refine ⟨U,e,?_⟩
  have y : (q:ℤ) ∣ dot (A-D • U) (v-x • Grad U) := Seven.dot_dvd _ d
  have w : (q:ℤ) ∣ dot v (U-T q) := Seven.dot_dvd _ e.near
  rw [as_dot] at t
  rw [show x*polar (A-D • U) U= -dot (A-D • U) (v-x • Grad U)-D*dot v (U-T q) by
    simp only [dot,polar,Grad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at t ⊢
    linear_combination t]
  exact dvd_sub (dvd_neg.mpr y) (dvd_mul_of_dvd_right w _)

#print axioms align
#print axioms charge_zero
end
end Band

end ThreeCubesResearch.QC
