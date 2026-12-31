import Dec30HABandTangent
import Dec30HAPortPacket

/-! The common multiplier and its projected labels can be chosen simultaneously for any fixed finite collection of centered rows. -/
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


theorem assemble (y : Centered n M p m P) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (dv : p ∣ M) (mp : 0 < M) (v : ∀ i < m, Gentle n M p (P i)) :
    ∃ C : ℤ, 0 < C ∧ ∀ N : ℕ, (∃ j : ℕ, N=p^j) → C < (N:ℤ) →
      ∃ (u h : ℕ) (w : ℤ) (F : ℕ → Vec → ℤ),
        Stage M N (Torus.scale m) u h w ∧ ∀ i < m,
        Label n C M (N^Torus.scale m) (N^(2*Torus.scale m-20*u)) h (P i) (F i) := by
  choose! D A l f using fun i (a : i < m) => y i a
  let r i := fee (D i) (A i) (l i)
  let C := (2*(M:ℤ)+4*m+5)+∑ i ∈ range m,r i
  have rp (i) (_ : i ∈ range m) : 0 ≤ r i := (fee_pos ..).le
  have e := sum_nonneg rp
  have b (i) (u : i < m) : r i ≤ C := (single_le_sum rp (mem_range.mpr u)).trans (by unfold C;omega)
  refine ⟨C,by unfold C;omega,?_⟩
  rintro N ⟨j,nj⟩ t
  have a : 2*M+1 ≤ N := by unfold C at t;omega
  have g : 4*m+4 ≤ N := by unfold C at t;omega
  let R := Torus.scale m
  have nq : N^R = p^(j*R) := by rw [nj,pow_mul]
  choose! x y' z mark using fun i (a : i < m) => center_mark (f i a) (v i a) pr nq
  obtain ⟨u,h,w,q,k,bh,d,co,nz,e',s⟩ := Torus.simultaneous M N m z a mp g
  have st : Stage M N R u h w := ⟨q,k,bh,d,co,nz,e'⟩
  have j' (i) (u' : i < m) : ∃ F, Label n C M (N^R) (N^(2*R-20*u)) h (P i) F := by
    obtain ⟨a,zr,l'⟩ := s i (mem_range.mpr u')
    obtain ⟨F,t⟩ := st.label (by omega) (f i u') nc ((b i u').trans_lt t) dv nj
      (mark i u') zr l'
    exact ⟨F,t.weaken (b i u')⟩
  choose! F v' using j'
  exact ⟨u,h,w,F,st,v'⟩

#print axioms assemble


end Band

end
end ThreeCubesResearch.HA
