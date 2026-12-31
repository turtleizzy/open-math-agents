import Dec31ACLine
import Dec31ACOne

/-! Rank two and assembly of the bounded reader in every rank. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

theorem square_move (p : D ∣ x-y) (q : D ∣ y^2) : D ∣ x^2 := by
  rw [show x^2=(x-y)*(x+y)+y^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left p _) q

theorem Along.read (w : Along n P V N i) (h : Large R n P) (hn : ¬ Represented n)
    (p : Bnd R 6 V) (q : Bnd R 6 N) (j : Fin 3) : ∃ u v, Read R n P j u v := by
  obtain ⟨u,v,nz,uc,vc,g⟩ := w.parameter h hn p q
  refine ⟨_,_,mul_ne_zero nz w.nz,
    ((vc.mul (p j)).plus (uc.mul (q j)) h.two).raise h.two (by decide),
    (vc.mul (q i)).raise h.two (by decide),fun m X f => ?_⟩
  apply square_move (y:=(u-v*X i)*N j)
  · convert dvd_mul_of_dvd_right (w.along m X f j) v using 1 <;> try rfl
    ring
  rw [mul_pow]
  exact dvd_mul_of_dvd_left (g m X f) _

theorem Small.along (h : Small R n P) (p : P A a) (q : P B b)
    (z : cross A B i ≠ 0) (e : ∀ C c, P C c → det A B C = 0) :
    ∃ V, Bnd R 6 V ∧ Bnd R 6 (cross A B) ∧ Along n P V (cross A B) i := by
  have ca : Bnd R 1 A := h.normal _ _ p
  have cb : Bnd R 1 B := h.normal _ _ q
  have ci : Bnd R 1 (basis i) := by
    intro j
    unfold basis
    have := h.big
    split <;> apply FR.single <;> norm_num <;> omega
  refine ⟨_,col_size h.two ca cb ci (h.charge _ _ p) (h.charge _ _ q) (zero_cost h.two 1),
    fun j => (ca.cross h.two cb j).raise h.two (by decide),z,?_,
    fun _ _ f => f.normal (cross A B) e⟩
  intro m X f j
  have r := col_fit (f.row _ _ p) (f.row _ _ q)
    (C:=basis i) (c:=X i) (by rw [basis_dot,sub_self];exact dvd_zero _) j
  have t : det A B (basis i) = cross A B i := by
    rw [←basis_dot i (cross A B)]
    unfold det dot
    ring
  simpa only [t,col,zero_mul,add_zero] using r

theorem Large.read (h : Large R n P) (hn : ¬ Represented n) (j : Fin 3) :
    ∃ u v, Read R n P j u v := by
  classical
  obtain ⟨A,a,p,z⟩ := h.someRow
  by_cases w : ∀ B b, P B b → cross A B = 0
  · exact h.one hn p z w j
  push Not at w
  obtain ⟨B,b,q,c⟩ := w
  by_cases f : ∀ C c, P C c → det A B C = 0
  · obtain ⟨i,t⟩ := exists_coord c
    obtain ⟨V,r,s,g⟩ := h.along p q t f
    exact g.read h hn r s j
  push Not at f
  obtain ⟨C,d,r,l⟩ := f
  exact h.three p q r l j

#print axioms Along.read
#print axioms Large.read

end
end ThreeCubesResearch.AC
