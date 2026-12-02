import ColoredMatchingPairs
import HarmonicFailureWindows

/-! Within an ordinary dense window, colors may be chosen after seeing
both the scale and all the prime witnesses. -/
noncomputable section
namespace ThreeCubesResearch.DyadicMatchingPairs
open Finset HarmonicFailureWindows
open scoped Classical

structure Match (A : Finset ℕ) (width h : ℕ) (compatible : ℕ → ℕ → Prop) where
  start : ℕ
  sum : ℕ
  pairs : Finset (Finset ℕ)
  count : h≤pairs.card
  data : ∀t∈pairs,t⊆A ∧ t.card=2 ∧ (∑p∈t,p)=sum ∧
    (∀p∈t,start≤p ∧ p<start+width) ∧ ∀p∈t,∀r∈t,compatible p r
  separate : ∀t∈pairs,∀u∈pairs,t≠u → Disjoint t u

theorem at_window (E : ℕ → Prop) {D M j h : ℕ} (dp : 0<D) (mp : 0<M) (hp : 0<h)
    (dense : 2^j≤D*(window E j).card) (f : ℕ → Fin M)
    (room : 128*h*M*D^2≤2^j) :
    Nonempty (Match (window E j) (128*h*M*D^2) h (fun p r => f p=f r)) := by
  let k := 32*D*M*h
  let W := 4*D*k
  have kp : 0<k := by dsimp [k];positivity
  have wp : 0<W := by dsimp [W];positivity
  have width : W=128*h*M*D^2 := by dsimp [W,k];ring
  obtain ⟨s,_,A,sub,sz,box⟩ := ShortColoredIntervals.block (window E j) (2^j) D 1 k dp (by decide) kp
    (fun _ => 0) (fun p hp => by simpa [pow_succ,mul_comm] using (mem_window.mp hp).2.1) dense
    (by simpa [width.symm,W] using room)
  have small (p) (hp : p∈A) : s≤p ∧ p<s+W := ⟨(box p hp).1,by simpa [W] using (box p hp).2.1⟩
  have count : 2*M≤A.card := by
    apply le_trans _ sz
    calc 2*M ≤ 32*D*M*1 := by
           have one : 2≤32*D := by omega
           simpa using Nat.mul_le_mul_right M one
         _ ≤ k := Nat.mul_le_mul_left _ hp
  have enough : 8*M*W*h≤A.card^2 := calc
    _ = k^2 := by dsimp [W,k];ring
    _ ≤ _ := Nat.pow_le_pow_left sz _
  obtain ⟨S,F,num,data,dis⟩ := ColoredMatchingPairs.equal A f s W h wp mp small count enough
  refine ⟨⟨s,S,F,num,?_,dis⟩⟩
  intro t ht
  obtain ⟨inA,card,sum,colors⟩ := data t ht
  exact ⟨inA.trans sub,card,sum,fun p hp => width ▸ small p (inA hp),colors⟩

#print axioms at_window
end ThreeCubesResearch.DyadicMatchingPairs
