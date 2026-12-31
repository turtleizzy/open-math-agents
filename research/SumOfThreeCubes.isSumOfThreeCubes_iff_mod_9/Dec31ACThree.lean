import Dec31ACSystem

/-! Three independent equations. The same cofactors parametrize the line for the next case. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

def Bnd (R : ℤ) (k : ℕ) (V : Vec) := ∀ i, Cost R k (V i)

theorem Bnd.cross (h : 2 ≤ R) (p : Bnd R k A) (q : Bnd R l B) :
    Bnd R (k+l+1) (Stride.cross A B) := by
  intro i
  have e (j t : Fin 3) : Cost R (k+l+1) (A j*B t-A t*B j) :=
    by simpa only [max_self] using ((p j).mul (q t)).minus ((p t).mul (q j)) h
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1

theorem Bnd.dot (h : 2 ≤ R) (p : Bnd R k A) (q : Bnd R l B) :
    Cost R (k+l+2) (Stride.dot A B) := by
  have e (j : Fin 3) := (p j).mul (q j)
  exact ((((e 0).plus (e 1) h).plus (e 2) h).raise h (by omega))

def col (A B C : Vec) (a b c : ℤ) : Vec :=
  fun i => a*cross B C i + b*cross C A i + c*cross A B i

theorem col_size (h : 2 ≤ R) (p : Bnd R 1 A) (q : Bnd R 1 B) (r : Bnd R 1 C)
    (u : Cost R 1 a) (v : Cost R 1 b) (w : Cost R 1 c) : Bnd R 6 (col A B C a b c) :=
  fun i => ((u.mul (q.cross h r i)).plus (v.mul (r.cross h p i)) h).plus
    (w.mul (p.cross h q i)) h

theorem col_fit (p : (m:ℤ) ∣ dot A X - a) (q : (m:ℤ) ∣ dot B X - b)
    (r : (m:ℤ) ∣ dot C X - c) (i : Fin 3) :
    (m:ℤ) ∣ col A B C a b c i - det A B C * X i := by
  have t := dvd_add (dvd_add (dvd_mul_of_dvd_right p (-cross B C i))
    (dvd_mul_of_dvd_right q (-cross C A i))) (dvd_mul_of_dvd_right r (-cross A B i))
  convert t using 1 <;> try rfl
  fin_cases i <;> simp [col,det,dot,cross] <;> ring

theorem Small.three (h : Small R n P) (p : P A a) (q : P B b) (r : P C c)
    (z : det A B C ≠ 0) (i : Fin 3) : ∃ u v, Read R n P i u v := by
  have ca : Bnd R 1 A := h.normal _ _ p
  have cb : Bnd R 1 B := h.normal _ _ q
  have cc : Bnd R 1 C := h.normal _ _ r
  refine ⟨_,_,read_linear h z (col_size h.two ca cb cc
    (h.charge _ _ p) (h.charge _ _ q) (h.charge _ _ r) i)
    ((ca.cross h.two cb).dot h.two cc) (by decide) (by decide) ?_⟩
  exact fun _ _ f => col_fit (f.row _ _ p) (f.row _ _ q) (f.row _ _ r) i

#print axioms Small.three

end
end ThreeCubesResearch.AC
