import Dec28XSClean

/-! At adjacent successful depths, a positive binary update can only
occur in a coordinate vanishing to at least half the available surplus. -/
namespace ThreeCubesResearch.XS.Binary

open Finset

theorem even_three {x y z : ℤ} (h : (4:ℤ) ∣ 3*(x^2+y^2+z^2)) :
    (2:ℤ)∣x ∧ (2:ℤ)∣y ∧ (2:ℤ)∣z := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by simpa using h :
    ((4:ℕ):ℤ) ∣ 3*(x^2+y^2+z^2))
  push_cast at e
  have table : ∀ a b c : ZMod 4, 3*(a^2+b^2+c^2)=0 → 2*a=0 ∧ 2*b=0 ∧ 2*c=0 := by
    decide
  have part {a : ℤ} (ha : 2*(a:ZMod 4)=0) : (2:ℤ)∣a := by
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*a) 4).mp (by push_cast; exact ha)
    norm_num at d
    omega
  obtain ⟨a,b,c⟩ := table _ _ _ e
  exact ⟨part a,part b,part c⟩

theorem squares {x y z : ℤ} {J : ℕ} (h : (2:ℤ)^(2*J) ∣ 3*(x^2+y^2+z^2)) :
    (2:ℤ)^J∣x ∧ (2:ℤ)^J∣y ∧ (2:ℤ)^J∣z := by
  induction J generalizing x y z with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,pow_add,show (2:ℤ)^2=4 by norm_num] at h
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := even_three ((dvd_mul_left _ _).trans h)
    have eq : 3*((2*a)^2+(2*b)^2+(2*c)^2)=3*(a^2+b^2+c^2)*4 := by ring
    rw [eq] at h
    obtain ⟨A,B,C⟩ := ih ((mul_dvd_mul_iff_right (by decide : (4:ℤ)≠0)).mp h)
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left _ A,mul_dvd_mul_left _ B,mul_dvd_mul_left _ C⟩

variable {x y z : Short} {J j N : ℕ} {n : ℤ}

theorem line_step (le : J≤j) (h : ∀ i, J ≤ i → i≤j → Clean x i) :
    ∃ a : ℤ, a^2=a ∧ x.val (j+1)=x.val j+2^j*a ∧
      ((2:ℤ)^J∣a*x.val j → x.val (j+1)=x.val j) := by
  rcases h j le le_rfl with e|⟨p,e⟩
  · exact ⟨0,by norm_num,by simpa using e,fun _ => e⟩
  refine ⟨1,by norm_num,by simpa using e,?_⟩
  intro d
  rw [one_mul] at d
  have dv : (2:ℤ)^J∣x.val J := by
    simpa using dvd_add (Exchange.congruent x le).dvd d
  have ev := Exchange.divisibility dv (x.bound J)
  have eq := frozen (x:=x) (J:=J) (by omega) le (fun i a b => h i a b.le)
  omega

theorem stationary {r s : ℕ} (le : 2*J≤j) (hr : 2*J≤r) (hs : 2*J≤s)
    (h : ∀ i, J ≤ i → i≤j → AllClean x y z i)
    (e : Precise n x y z j r)
    (f : Precise n x y z (j+1) s) :
    x.val (j+1)=x.val j ∧ y.val (j+1)=y.val j ∧ z.val (j+1)=z.val j := by
  have lj : J≤j := by omega
  obtain ⟨a,aa,ea,da⟩ := line_step lj (x:=x) (fun i l u => (h i l u).1)
  obtain ⟨b,bb,eb,db⟩ := line_step lj (x:=y) (fun i l u => (h i l u).2.1)
  obtain ⟨c,cc,ec,dc⟩ := line_step lj (x:=z) (fun i l u => (h i l u).2.2)
  have e' : Precise n x y z j (2*J) :=
    (pow_dvd_pow (2:ℤ) (Nat.add_le_add_left hr j)).trans e
  have f' : Precise n x y z (j+1) (2*J) :=
    (pow_dvd_pow (2:ℤ) (Nat.add_le_add_left hs (j+1))).trans f
  unfold Precise at f'
  rw [ea,eb,ec] at f'
  have g := tangent_dvd a b c _ _ _ n le e' f'
  have sq : (2:ℤ)^(2*J)∣3*((a*x.val j)^2+(b*y.val j)^2+(c*z.val j)^2) := by
    rw [mul_pow,mul_pow,mul_pow,aa,bb,cc]
    exact g
  obtain ⟨u,v,w⟩ := squares sq
  exact ⟨da u,db v,dc w⟩

def stretch (J : ℕ) := J+(2*J)*(2*J)

theorem general_window {L H : ℕ} {r : ℕ → ℕ} (jh2 : 2*J≤H) (growth : ∀ j≥H, 2*J≤r j)
    (small : |n|<2^J) (hn : ¬ Represented n)
    (h : Precise n x y z N 0) (hl : H≤L) (le : L≤N)
    (c : ∀ j, J≤j → j<L → AllClean x y z j) {W : Finset ℕ}
    (acc : ∀ j≤N, j∉W → Precise n x y z j (r j)) :
    L < 9*H+8+3*(H+2*W.card)^3 := by
  let S := W∪W.image (fun j => j-1)
  have card : S.card≤2*W.card := (card_union_le _ _).trans (by
    have := card_image_le (s:=W) (f:=fun j => j-1)
    omega)
  have jh : J≤H := by omega
  have high := small.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) jh)
  refine (window high hn h hl le (fun j a b => c j (jh.trans a) b) (S:=S) ?_).trans_le ?_
  · intro j a b s
    have u : j∉W := fun e => s (mem_union.mpr (Or.inl e))
    have v : j+1∉W := fun e =>
      s (mem_union.mpr (Or.inr (mem_image.mpr ⟨j+1,e,by simp⟩)))
    apply stationary (jh2.trans a) (growth _ a) (growth (j+1) (by omega))
    · exact fun i l r => c i l (lt_of_le_of_lt r b)
    · exact acc _ (by omega) u
    · exact acc _ (by omega) v
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_left card _) _)) _

theorem stretch_le (J : ℕ) : 2*J≤stretch J := by
  unfold stretch
  nlinarith

theorem stretch_growth (J j : ℕ) (a : stretch J≤j) : 2*J≤Nat.sqrt j :=
  Nat.le_sqrt.mpr (by unfold stretch at a; omega)

theorem surplus_window {L : ℕ} (small : |n|<2^J) (hn : ¬ Represented n)
    (h : Precise n x y z N 0) (hl : stretch J≤L) (le : L≤N)
    (c : ∀ j, J≤j → j<L → AllClean x y z j) {W : Finset ℕ}
    (acc : ∀ j≤N, j∉W → Precise n x y z j (Nat.sqrt j)) :
    L < 9*stretch J+8+3*(stretch J+2*W.card)^3 :=
  general_window (stretch_le J) (stretch_growth J) small hn h hl le c acc

#print axioms general_window
#print axioms squares
#print axioms stationary
#print axioms surplus_window
end ThreeCubesResearch.XS.Binary
