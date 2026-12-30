import Dec30NXBReduce

/-! Eight reduced forms of discriminant 465 and explicit certificates for two representatives. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

abbrev Classes (a b : ℤ) : Prop :=
  (a=1 ∧ b=1) ∨
  (a=2 ∧ b=1) ∨
  (a=3 ∧ b=3) ∨
  (a=4 ∧ b=1) ∨
  (a=5 ∧ b=5) ∨
  (a=6 ∧ b=3) ∨
  (a=8 ∧ b=7) ∨
  (a=10 ∧ b=5)

theorem classes : ∀ a b : Fin 11, 0 < (a.val:ℤ) → b≤a →
    4*(a.val:ℤ)∣465-(b.val:ℤ)^2 → Classes a.val b.val := by
  decide +kernel

theorem alternatives {n r : ℤ} (h : 4*n∣r^2-465) :
    Signed n 1 (-25) 40 ∨ Signed n (-5) 25 (-8) := by
  obtain ⟨a,b,c,i,j,k,_,v,l,q⟩ := reduce (by decide : (0:ℤ)<465)
    (by intro z;rcases le_or_gt z (-22) with g|g
        · nlinarith
        rcases le_or_gt z 21 with g|g
        · nlinarith
        nlinarith) h
  have s : a≤10 := by by_contra!;nlinarith
  have e : Classes a b := by
    have z := classes ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩ (by simp;omega)
      (by rw [Fin.le_def];simp;omega)
    simpa only [Int.toNat_of_nonneg i.le,Int.toNat_of_nonneg j] using
      z (by simp only [Int.toNat_of_nonneg i.le,Int.toNat_of_nonneg j];exact ⟨-c,by linear_combination -l⟩)
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have cc : c=-116 := by norm_num at l;omega
    subst c
    left
    exact q.change (s:=(-1)) (t:=12) (u:=0) (v:=1)
      (by constructor <;> norm_num)
  · have cc : c=-58 := by norm_num at l;omega
    subst c
    right
    exact q.neg.change (s:=1) (t:=6) (u:=3) (v:=17)
      (by constructor <;> norm_num)
  · have cc : c=-38 := by norm_num at l;omega
    subst c
    right
    exact q.change (s:=11) (t:=(-34)) (u:=32) (v:=(-99))
      (by constructor <;> norm_num)
  · have cc : c=-29 := by norm_num at l;omega
    subst c
    left
    exact q.change (s:=12) (t:=(-31)) (u:=7) (v:=(-18))
      (by constructor <;> norm_num)
  · have cc : c=-22 := by norm_num at l;omega
    subst c
    right
    exact q.neg.change (s:=(-1)) (t:=2) (u:=0) (v:=1)
      (by constructor <;> norm_num)
  · have cc : c=-19 := by norm_num at l;omega
    subst c
    left
    exact q.neg.change (s:=2) (t:=3) (u:=1) (v:=2)
      (by constructor <;> norm_num)
  · have cc : c=-13 := by norm_num at l;omega
    subst c
    right
    exact q.neg.change (s:=0) (t:=1) (u:=1) (v:=2)
      (by constructor <;> norm_num)
  · have cc : c=-11 := by norm_num at l;omega
    subst c
    left
    exact q.change (s:=5) (t:=7) (u:=3) (v:=4)
      (by constructor <;> norm_num)

#print axioms classes
#print axioms alternatives
end Toric.Binary

end ThreeCubesResearch.NX
