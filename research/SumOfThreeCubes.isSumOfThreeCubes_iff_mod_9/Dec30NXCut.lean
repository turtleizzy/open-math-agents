import Dec30NXSurface

/-! Pseudo-division by the quadratic relation in the second variable. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Root.Runge

noncomputable def pa (n Q : ℝ) : ℝ[X] := X*(X^4-C (14*n)*X+C Q)
noncomputable def pb (n Q : ℝ) : ℝ[X] := C (11*n)*X^3-C Q*X^2-C (n^2)
noncomputable def pd (n Q : ℝ) : ℝ[X] := C (18*n^2)*X-C (n*Q)

@[simp] theorem eval_a (n Q x : ℝ) : (pa n Q).eval x=a n Q x := by simp [pa,a]
@[simp] theorem eval_b (n Q x : ℝ) : (pb n Q).eval x=b n Q x := by simp [pb,b]
@[simp] theorem eval_d (n Q x : ℝ) : (pd n Q).eval x=d n Q x := by simp [pd,d]

def Cut (n Q : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (e : ℕ) (L T : ℝ[X]), ∀ x w, F n Q x w=0 →
    (d n Q x)^e*f x w=L.eval x+w*T.eval x

namespace Cut

variable {n Q : ℝ} {f g : ℝ → ℝ → ℝ}

theorem const (z : ℝ) : Cut n Q (fun _ _ => z) := by
  exact ⟨0,C z,0,by intros;simp⟩

theorem first : Cut n Q (fun x _ => x) := by
  exact ⟨0,X,0,by intros;simp⟩

theorem second : Cut n Q (fun _ w => w) := by
  exact ⟨0,0,1,by intros;simp⟩

theorem add (hf : Cut n Q f) (hg : Cut n Q g) : Cut n Q (fun x w => f x w+g x w) := by
  obtain ⟨e,L,T,hl⟩ := hf
  obtain ⟨i,U,V,hu⟩ := hg
  refine ⟨e+i,(pd n Q)^i*L+(pd n Q)^e*U,(pd n Q)^i*T+(pd n Q)^e*V,?_⟩
  intro x w h
  simp only [eval_add,eval_mul,eval_pow,eval_d]
  linear_combination (d n Q x)^i*hl x w h + (d n Q x)^e*hu x w h

theorem mul (hf : Cut n Q f) (hg : Cut n Q g) : Cut n Q (fun x w => f x w*g x w) := by
  obtain ⟨e,L,T,hl⟩ := hf
  obtain ⟨i,U,V,hu⟩ := hg
  refine ⟨e+i+1,pd n Q*L*U-pa n Q*T*V,pd n Q*(L*V+T*U)-pb n Q*T*V,?_⟩
  intro x w h
  simp only [eval_add,eval_sub,eval_mul,eval_d,eval_a,eval_b]
  rw [show (d n Q x)^(e+i+1)*(f x w*g x w)=d n Q x*
    ((d n Q x)^e*f x w)*((d n Q x)^i*g x w) by ring,hl x w h,hu x w h]
  unfold F at h
  linear_combination T.eval x*V.eval x*h

theorem pow (hf : Cut n Q f) (k : ℕ) : Cut n Q (fun x w => (f x w)^k) := by
  induction k with
  | zero => simpa using (const (n:=n) (Q:=Q) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {p : ι → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ s, Cut n Q (p i)) :
    Cut n Q (fun x w => ∑ i ∈ s, p i x w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (n:=n) (Q:=Q) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

#print axioms add
#print axioms mul
#print axioms sum
end Cut
end Root.Runge

end ThreeCubesResearch.NX
