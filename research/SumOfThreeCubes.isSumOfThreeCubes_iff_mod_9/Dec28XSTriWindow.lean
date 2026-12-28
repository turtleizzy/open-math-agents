import Dec28XSTriCommon

/-! Finite windows of balanced digits for any n congruent to 3 modulo 9. -/
namespace ThreeCubesResearch.XS.Tri.Early

variable {n : ℤ} {x y z : Ternary} {i j J K r : ℕ}

structure Window (x y z : Ternary) (n : ℤ) (J r : ℕ) : Prop where
  target : 9∣n-3
  start : 2≤J
  good : ∀ j, J≤j → j≤r → Good x y z n r j

def Same (x y z : Ternary) (i j : ℕ) : Prop :=
  x.val i=x.val j ∧ y.val i=y.val j ∧ z.val i=z.val j

theorem Window.step (t : Window x y z n J r) (hj : J≤j) (hr : j<r) :
    y.step j=x.step j ∧ z.step j=x.step j :=
  (t.good j hj hr.le).early (t.good (j+1) (by omega) hr) t.target (t.start.trans hj) hr

theorem Window.quiet (t : Window x y z n J r) (hk : J≤K) (kr : K≤r)
    (h : ∀ j, J≤j → j<K → x.step j=0) : Same x y z K J := by
  induction K,hk using Nat.le_induction with
  | base => exact ⟨rfl,rfl,rfl⟩
  | succ i hi ih =>
    obtain ⟨u,v⟩ := t.step hi kr
    have g := ih (by omega) (fun j p q => h j p (by omega))
    unfold Same at *
    simpa [x.next i,y.next i,z.next i,u,v,h i hi (by omega)] using g

theorem Window.shift (t : Window x y z n J r) (hj : J≤j) (hr : j<r) (a : x.step j≠0) :
    27∣n-12 ∧ Same x y z r (j+1) := by
  have j2 := t.start.trans hj
  obtain ⟨u,v⟩ := t.step hj hr
  obtain ⟨e,s,q⟩ := (t.good j hj hr.le).common (t.good (j+1) (by omega) hr)
    t.target j2 (by omega) a u v
  suffices fixed : ∀ i, j+1 ≤ i → i ≤ r → Same x y z i (j+1) from ⟨e,fixed r hr le_rfl⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact fun _ => ⟨rfl,rfl,rfl⟩
  | succ i hi ih =>
    intro ir
    obtain ⟨b,c⟩ := t.step (by omega : J ≤ i) ir
    obtain ⟨p,m,l⟩ := ih (by omega)
    have f : x.step i=0 := by
      by_contra nz
      have g := ((t.good i (by omega) (by omega)).common
        (t.good (i+1) (by omega) ir) t.target (by omega) (by omega) nz b c).2.2
      rw [p,m,l,x.next j,y.next j,z.next j,u,v] at g
      exact no_second j2 (by omega) (jump_unit (x.short j) a) s
        (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _) q g
    simp [Same,x.next i,y.next i,z.next i,b,c,f,p,m,l]

theorem Same.transfer (s : Same x y z K J) (h : Good x y z n r K) :
    (3:ℤ)^(K+(r+1))∣x.val J^3+y.val J^3+z.val J^3-n := by
  unfold Good at h
  rwa [s.1,s.2.1,s.2.2] at h

theorem Same.hit (s : Same x y z K J) (h : Good x y z n r K)
    (small : 2*|n|<3^(3*J)) (enough : 3*J≤K+(r+1)) :
    x.val J^3+y.val J^3+z.val J^3=n := by
  have b (d : Ternary) : 8*|d.val J^3|≤3^(3*J) := by
    have g := pow_le_pow_left₀ (by positivity) (d.centered J).le 3
    rw [abs_pow,Nat.mul_comm 3 J,pow_mul]
    rw [mul_pow] at g
    norm_num at g
    exact g
  apply sub_eq_zero.mp
  apply Exchange.divisibility ((pow_dvd_pow (3:ℤ) enough).trans (s.transfer h))
  apply (abs_sub _ _).trans_lt
  have u := (abs_add_le (x.val J^3+y.val J^3) (z.val J^3)).trans
    (add_le_add (abs_add_le (x.val J^3) (y.val J^3)) le_rfl)
  linarith only [u,b x,b y,b z,small,show (0:ℤ)<3^(3*J) by positivity]

#print axioms Window.shift
#print axioms Same.hit
end ThreeCubesResearch.XS.Tri.Early
