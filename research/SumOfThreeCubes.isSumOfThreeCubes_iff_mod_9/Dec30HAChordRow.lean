import Dec30HAChordValue

/-! A single coherent row uses the tangent center on denominator primes and the second point everywhere else. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice
variable {X Y Z : Vec} {U : ℕ → Vec}

theorem cut_unique (h : Cut E q g B) (k : Cut E q a b) : a=g ∧ b=B := by
  have hb := (part_eq k).symm.trans (part_eq h)
  subst b
  exact ⟨Nat.eq_of_mul_eq_mul_right h.bp (k.eq.trans h.eq.symm),rfl⟩

structure Secondary (n D E : ℤ) (X Y : Vec) (C : ℤ) (T : ℕ → Vec) : Prop where
  row : Row n T
  pos : 0 < C
  data : ∀ q g B : ℕ, Cut E q g B →
    Same ((g:ℤ)^2) (E • T q) Y ∧ Same B (D • T q) X ∧
    polar (T q) X = n*D^2 ∧ sz (T q) ≤ C*q*g

theorem secondary (p : Chord n D E X Y) (nz : E≠0) :
    ∃ C T, Secondary n D E X Y C T := by
  have ex (q : ℕ) (u : 0 < q) :
      ∃ a b : ℤ, ∀ g B : ℕ, Cut E q g B → Weights D E B g a b := by
    obtain ⟨g,B,k⟩ := cut E u
    obtain ⟨a,b,c⟩ := Splice.weights (by exact_mod_cast k.bp) (by exact_mod_cast k.gp)
      nz p.cop (k.bcop p.cop.symm).symm k.dg.symm (k.bcop k.dg).symm
    refine ⟨a,b,?_⟩
    intro g' B' z
    obtain ⟨rfl,rfl⟩ := cut_unique k z
    exact c
  choose! a b spec using ex
  let T q := mix (a q) (b q) X Y
  let C := 1+|E| *sz X+(|D|+1)*sz Y
  have cap : 0 < C := by
    have := sz_nonneg X
    have := sz_nonneg Y
    unfold C
    positivity
  refine ⟨C,T,⟨?_,?_⟩,cap,?_⟩
  · intro q r u v d i
    obtain ⟨g,B,k⟩ := cut E u
    obtain ⟨f,H,t⟩ := cut E v
    obtain ⟨dg,dB⟩ := k.next t d
    obtain ⟨sa,sb⟩ := (spec q u g B k).delta (spec r v f H t)
      (k.bcop p.cop.symm).symm k.dg.symm (k.bcop k.dg).symm dB dg
    rw [←k.int_eq,mul_comm]
    unfold T mix
    rw [add_sub_add_comm,←sub_mul,←sub_mul]
    exact dvd_add (dvd_mul_of_dvd_left sa (X i)) (dvd_mul_of_dvd_left sb (Y i))
  · intro q u
    obtain ⟨g,B,k⟩ := cut E u
    rw [←k.int_eq,mul_comm]
    exact precision p (spec q u g B k)
  intro q g B k
  have u : 0 < q := k.eq ▸ Nat.mul_pos k.gp k.bp
  have w := spec q u g B k
  refine ⟨?_,at_start w X Y,?_,?_⟩
  · intro i
    change E*(a q*X i+b q*Y i) ≡ Y i [ZMOD (g:ℤ)^2]
    apply Int.modEq_iff_dvd.mpr
    rw [show Y i-E*(a q*X i+b q*Y i)=a q*(D*Y i-E*X i) by linear_combination -Y i*w.eq]
    exact dvd_mul_of_dvd_left w.left _
  · have s := p.start
    have t := p.tangent
    unfold cube at s
    unfold T mix polar
    unfold polar at t
    linear_combination a q*s+b q*t+n*D^2*w.eq
  apply FX.Mesh.bound
  intro i
  have l : |E| *|X i|+(|D|+1)*|Y i| ≤ C :=
    (add_le_add (mul_le_mul_of_nonneg_left (coord X i) (abs_nonneg E))
      (mul_le_mul_of_nonneg_left (coord Y i) (by positivity : 0 ≤ |D|+1))).trans
      (by unfold C;linarith)
  refine (Splice.scale w (X i) (Y i)).trans ?_
  rw [←k.int_eq]
  exact (mul_le_mul_of_nonneg_right l (by positivity : (0:ℤ) ≤ B*(g:ℤ)^2)).trans_eq (by ring)

#print axioms secondary

end
end ThreeCubesResearch.HA
