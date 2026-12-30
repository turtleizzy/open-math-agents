import Dec30QCLineGlobal
import Dec30QCLineReach

/-! Joint interpolation at arbitrary prime powers on one fixed integral line. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {s : Finset ℕ} {u : Bool} {n a b M x y z : ℤ}

def simultaneous (s : Finset ℕ) (n M N R S x y z : ℤ) :=
  ∀ k : ℕ → ℕ, ∀ w : ℕ → ℤ, (∀ p ∈ s, special p → (modulus p:ℤ) ∣ w p-n) →
  ∀ l : ℕ, ∃ j : ℤ, (l:ℤ)<j ∧
    ∀ p ∈ s, (p:ℤ)^(k p) ∣ w p-axis M N R S x y z j

theorem sync (hs : ∀ p ∈ s, p.Prime)
    (hf : Frame M (size a b) (real u a b) (imag u a b))
    (hr : Row M (size a b) (real u a b) (imag u a b) x y z)
    (hv : ∀ p ∈ s, valid p u n a b M) :
    simultaneous s n M (size a b) (real u a b) (imag u a b) x y z := by
  intro k w hw l
  have h (p : ℕ) : ∃ i : ℤ, p ∈ s →
      (p:ℤ)^(k p) ∣ w p-axis M (size a b) (real u a b) (imag u a b) x y z i := by
    by_cases hp : p ∈ s
    · let : Fact p.Prime := ⟨hs p hp⟩
      obtain ⟨hn,hk,ht,hv'⟩ := hv p hp
      have he : valid p u (w p) a b M := by
        refine ⟨hn,hk,?_,hv'⟩
        intro hf'
        have eq : (n:ZMod (modulus p))=w p := by
          rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
          exact hw p hp hf'
        rw [←eq]
        exact ht hf'
      obtain ⟨i,hi⟩ := (reach_perm hf hr he (k p)).1
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose i hi using h
  obtain ⟨j,hj,r⟩ := choose_res hs (q:=fun p => p^(k p))
    (fun p _ => ⟨k p,rfl⟩) (fun p => (i p:ZMod (p^(k p)))) l
  refine ⟨j,hj,?_⟩
  intro p hp
  have ht := hi p hp
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,cast_axis] at ht ⊢
  rw [r p hp]
  exact ht

def localLine (s : Finset ℕ) (n M N R S x y z : ℤ) : Prop :=
  Frame M N R S ∧ Row M N R S x y z ∧
  (∀ j : ℤ, IsCoprime (y+j*dy M N S) (z+j*dz M N R S)) ∧
  simultaneous s n M N R S x y z ∧
  ∀ p ∈ s, ¬special p → ∀ k : ℕ, Function.Bijective (values (p^k) M N R S x y z)

theorem local_lines (hs : ∀ p ∈ s, p.Prime) (hn : fits u (n:ZMod 27).val) (l : ℕ) :
    ∃ a b : ℤ, (l:ℤ)<a ∧ (l:ℤ)<b ∧ ∀ w : ℕ,
      ∃ M x y z : ℤ, (w:ℤ)<M ∧ localLine s n M (size a b) (real u a b) (imag u a b) x y z := by
  have hs' (p : ℕ) (hp : p ∈ insert 3 s) : p.Prime :=
    (Finset.mem_insert.mp hp).elim (fun e => e.symm ▸ (by decide : Nat.Prime 3)) (hs p)
  obtain ⟨a,b,ha,hb,t⟩ := choose_frame hs' (Finset.mem_insert_self ..) hn l
  refine ⟨a,b,ha,hb,?_⟩
  intro w
  obtain ⟨M,hM,hf,⟨x,y,z,hr⟩,hv⟩ := t w
  have h (p : ℕ) (hp : p ∈ s) := hv p (Finset.mem_insert_of_mem hp)
  refine ⟨M,x,y,z,hM,hf,hr,fun j => row_cop (along hf hr j),sync hs hf hr h,?_⟩
  intro p hp hn' k
  let : Fact p.Prime := ⟨hs p hp⟩
  exact (reach_perm hf hr (h p hp) k).2 hn'

#print axioms sync
#print axioms local_lines

end Line

end ThreeCubesResearch.QC
