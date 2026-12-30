import Dec30VTReach

/-! Detect arbitrary indexed families at a price depending on their indices alone. -/
namespace ThreeCubesResearch.VT.Index

open WT CubeDetect Monitor Finset
open scoped Classical

set_option maxHeartbeats 1800000

noncomputable section

abbrev Table := ℕ → ℕ → ℤ

variable (T : Table) {m : ℤ} {k t z : ℕ}

/-- The auxiliary row at index zero lists every signed integer. -/
def read : ℕ → ℕ → ℤ
  | 0,j => Equiv.intEquivNat.symm j
  | i+1,j => T i j

def Has (m : ℤ) (z : ℕ) := ∃ i j : ℕ, read T i j=m ∧ (i+1)*(j+1)=z

theorem available (m : ℤ) : ∃ z : ℕ, Has T m z :=
  ⟨_,0,Equiv.intEquivNat m,by simp [read],rfl⟩

def code (m : ℤ) := Nat.find (available T m)

theorem short (i j : ℕ) : code T (T i j) ≤ (i+2)*(j+1) :=
  Nat.find_min' (available T _) ⟨i+1,j,rfl,rfl⟩

def cost (m : ℤ) : ℝ := 1/height (code T m)

theorem positive : Pos (cost T) := by
  intro x _
  obtain ⟨i,j,_,e⟩ := Nat.find_spec (available T x)
  have a : 0<code T x := by rw [←show _=code T x from e];positivity
  have v := height_pos a
  unfold cost
  positivity

theorem allows : Allow (cost T) (1/2) := by
  intro U _
  have d (x : ℤ) : Has T x (code T x) := Nat.find_spec (available T x)
  unfold Has at d
  choose i j h using d
  let c : ℤ → ℕ × ℕ := fun x => (i x+1,j x+1)
  have u : Set.InjOn c (↑U : Set ℤ) := by
    intro x _ y _ e
    have a : i x=i y := Nat.succ.inj (congrArg Prod.fst e)
    have b : j x=j y := Nat.succ.inj (congrArg Prod.snd e)
    rw [←(h x).1,a,b,(h y).1]
  have z : Cells (U.image c) := by
    intro v l
    obtain ⟨x,_,rfl⟩ := mem_image.mp l
    exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩
  have q := pairs z
  rw [sum_image u] at q
  apply le_trans _ q
  exact sum_le_sum fun x _ => by simp [cost,c,(h x).2]

def Detects (f : ℕ → ℕ) := Universal f ∧
  ∀ (i j k t : ℕ), Noncube (T i j) → Through f k t (T i j) →
    2*3^t ≤ 9*2^k*height ((i+2)*(j+1))

theorem indexed (B : ℕ) : ∃ f, f 0=B ∧ Detects T f := by
  obtain ⟨f,y,r,w⟩ := quantitative (positive T) (allows T) (by norm_num) B
  refine ⟨f,y,r,?_⟩
  intro i j k t v h
  have q := w k t _ v h
  have z : 0<(height (code T (T i j)):ℝ) := one_div_pos.mp (positive T _ v)
  rw [cost,←mul_div_assoc,mul_one] at q
  have g := (div_le_iff₀ z).mp q
  have a : 2*(3:ℝ)^t ≤ 9*2^k*(height (code T (T i j)):ℝ) := by linarith only [g]
  refine le_trans ?_ (Nat.mul_le_mul_left (9*2^k) (mono_height (short T i j)))
  exact_mod_cast a

#print axioms indexed

end

end ThreeCubesResearch.VT.Index
