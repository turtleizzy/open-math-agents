import Dec31ACHit
import Dec31ACTest

/-! Reading an affine equation on every prime of a squarefree product. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

theorem squarefree_dvd (f : Squarefree s)
    (g : ∀ p : ℕ, p.Prime → p ∣ s → (p:ℤ) ∣ x) : (s:ℤ) ∣ x := by
  apply Int.natCast_dvd.mpr
  apply (f.dvd_pow_iff_dvd f.ne_zero (y:=x.natAbs)).mp
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p r hp pd
  by_cases z : r = 0
  · simp [z]
  have e := Int.natCast_dvd.mp (g p hp ((dvd_pow_self p z).trans pd))
  have u : r < s := Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hp.two_le r).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero f.ne_zero) pd))
  exact (pow_dvd_pow_of_dvd e r).trans (pow_dvd_pow _ u.le)

/-- Besides the common residue X, each base has its own chosen hit Z.
Only one additional hit is needed per prime factor of s. -/
structure Fan (n : ℤ) (s : ℕ) (X : Vec) (q : ℕ) (Z : Vec) : Prop where
  pos : 0 < q
  base : Hit n q Z
  next : ∀ p : ℕ, p.Prime → p ∣ s → ∃ Y, Hit n q Y ∧
    (∀ i, (q:ℤ) ∣ Y i-Z i) ∧ (∀ i, (p:ℤ) ∣ Y i-X i)

structure Note (s : ℕ) (X : Vec) (q : ℕ) (Z W : Vec) (a : ℤ) : Prop where
  nz : W ≠ 0
  dir : Seven.parallel q W Z
  size : sz W^4 ≤ (q:ℤ)^3
  charge : |a| ≤ (q:ℤ)^2
  exact : dot W Z = a
  read : (s:ℤ) ∣ dot W X-a

theorem Fan.note (f : Fan n s X q Z) (hn : n ≠ 0)
    (l : (8*|n|)^4 ≤ (q:ℤ)) (e : Squarefree s) :
    ∃ W a, Note s X q Z W a := by
  obtain ⟨W,v,p,u⟩ := box f.pos hn f.base.legal
  refine ⟨W,dot W Z,v,p,height_budget l u,?_,rfl,?_⟩
  · apply (Seven.dot_le W Z).trans
    linarith only [f.base.short u,mul_nonneg (sz_nonneg W) (sz_nonneg Z)]
  apply squarefree_dvd e
  intro r hr rd
  obtain ⟨Y,y,c,g⟩ := f.next r hr rd
  rw [f.base.equal y c p u,commute W X,commute W Y]
  exact dvd_sub_comm.mp (dot_change g W)

#print axioms Fan.note

end
end ThreeCubesResearch.AC
