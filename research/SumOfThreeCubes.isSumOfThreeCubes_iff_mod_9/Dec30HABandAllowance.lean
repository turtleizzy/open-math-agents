import Dec30HABandDensity
import Dec30HABandMenu

/-! Any fixed exceptional count exponent below one third is admissible. The height bound allows a corresponding positive increase over four thirds. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


def Allowance (n : ℤ) (P : ℕ → ℕ → Vec) (m a b : ℕ) :=
  ∃ C : ℕ, 0 < C ∧ ∀ H : ℕ, ∃ E : Finset ℕ,
    E.card^b ≤ C*H^a ∧ ∀ q : ℕ, 0 < q → q ≤ H → q ∉ E →
    ∃ i < m, ∃ Y, Hit n (P i) q Y ∧
      sz Y^(18*rate m a) ≤ (C:ℤ)*(q:ℤ)^(24*rate m a+1)

theorem excludes_weak (y : Centered n M p m P) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (mp : 0 < M) (s : 0 < m) (v : ∀ i < m, Gentle n M p (P i))
    (f : 3*a < b) (c : Allowance n P m a b) : False := by
  obtain ⟨A,_,w⟩ := c
  obtain ⟨J,t⟩ := dense y nc pr mp s v f A
  obtain ⟨S,g,e⟩ := t J le_rfl
  obtain ⟨E,d,h⟩ := w J
  have sub : S ⊆ E := by
    intro j r
    obtain ⟨p,l,_,q,z⟩ := e j r
    by_contra bad
    obtain ⟨i,k,X,u,b⟩ := h j p q bad
    exact (z i k X u).not_ge (absorb l p b)
  exact g.not_ge ((Nat.pow_le_pow_left (card_le_card sub) b).trans d)

theorem common (u : Shared n P m) (s : 0 < m)
    (f : ¬IsSumOfThreeCubes n) :
    ∃ M p, 0 < M ∧ Nat.Prime p ∧ Centered n M p m P := by
  obtain ⟨D,A,M,nz,mp,w⟩ := u
  have y (i) (t : i < m) := RootBarrier.of_progression (w i t).1 mp (w i t).2
  by_contra! bad
  have k : ∀ i, D ∣ A i := by
    let rec h {D : ℤ} {A : Vec} {M : ℕ}
        (y : ∀ i < m, RootBarrier.Fixed n D A M (P i)) (nz : D≠0) :
        ∀ i, D ∣ A i := by
      by_cases u : D.natAbs=1
      · exact fun i => (Int.isUnit_iff.mpr (by simpa using Int.natAbs_eq_iff.mp u)).dvd
      obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd u
      have d := Int.natCast_dvd.mpr dv
      obtain ⟨e,he⟩ := Int.natCast_dvd.mpr dv
      have ne : e ≠ 0 := fun h => nz (by rw [he,h,mul_zero])
      have g : ∀ l, ∃ t, A l=(p:ℤ)*t := by
        intro l
        by_contra no
        exact bad M p (y 0 s).pos hp (fun i h =>
          ⟨D,A,l,(y i h).row,nz,(y i h).level,d,no,fun _ => outside (y i h)⟩)
      choose U y' using g
      have c := h (A:=U) (M:=M*p) (fun i t => (y i t).divide hp.pos he y') ne
      intro i
      rw [he,y']
      exact mul_dvd_mul_left _ (c i)
    termination_by D.natAbs
    decreasing_by
      rw [he,Int.natAbs_mul,Int.natAbs_natCast]
      have := hp.one_lt
      have : 0 < e.natAbs := Int.natAbs_pos.mpr ne
      nlinarith
    exact h y nz
  obtain ⟨x,hx⟩ := k 0
  obtain ⟨y',hy⟩ := k 1
  obtain ⟨z,hz⟩ := k 2
  refine f ⟨x,y',z,mul_left_cancel₀ (pow_ne_zero 3 nz) ?_⟩
  have e := (y 0 s).level
  rw [cube,hx,hy,hz] at e
  linear_combination -e

#print axioms excludes_weak
#print axioms common

end Band

end
end ThreeCubesResearch.HA
