import Dec28XSSquare

/-! Explicit polynomial length thresholds with a variable set of transitions
and a separate budget of failed congruences. -/
namespace ThreeCubesResearch.XS.Binary

open Finset

def repeatFrom (g : ℕ → ℕ) (J : ℕ) : ℕ → ℕ
  | 0 => J
  | b+1 => repeatFrom g (g J) b

theorem repeat_ge {g : ℕ → ℕ} (inc : ∀ J, J≤g J) (J b : ℕ) : J≤repeatFrom g J b := by
  induction b generalizing J with
  | zero => exact le_rfl
  | succ b ih => exact (inc _).trans (ih _)

theorem clean_interval {g : ℕ → ℕ} (inc : ∀ J, J≤g J) {c : ℕ → Prop}
    {N J : ℕ} (B : Finset ℕ) (good : ∀ i, J ≤ i → i<N → i∉B → c i)
    (length : repeatFrom g J (B.card+1)≤N) :
    ∃ L≥J, g L≤N ∧ ∀ j, L≤j → j<g L → c j := by
  induction B using Finset.strongInductionOn generalizing J with
  | _ B ih =>
    rw [repeatFrom] at length
    have le := (repeat_ge inc _ _).trans length
    by_cases e : ∃ i∈B, J ≤ i ∧ i<g J
    · obtain ⟨i,m,ji,ig⟩ := e
      obtain ⟨L,hL,u,h⟩ := ih _ (erase_ssubset m) (J:=g J)
        (fun j a b t => good j (ji.trans (by omega)) b
          (fun bj => t (mem_erase.mpr ⟨by omega,bj⟩))) (by
            rw [card_erase_of_mem m,Nat.sub_add_cancel (card_pos.mpr ⟨_,m⟩)]
            exact length)
      exact ⟨L,(inc _).trans hL,u,h⟩
    · exact ⟨J,le_rfl,le,fun j a b => good j a (b.trans_le le) (fun m => e ⟨j,m,a,b⟩)⟩

def cost (W H : ℕ) := 9*H+8+3*(H+W)^3

def supportBound (W J b : ℕ) := repeatFrom (cost W) J b

def lengthBound (W J b : ℕ) := repeatFrom (fun j => cost W (stretch j)) J b

variable {n : ℤ} {J N : ℕ} {x y z : Short} {B W : Finset ℕ}

theorem support_recover (small : |n|<2^J) (h : Precise n x y z N 0)
    (good : ∀ j<N, j∉B → AllClean x y z j)
    (fixed : ∀ j<N, j∉W → x.val (j+1)=x.val j ∧ y.val (j+1)=y.val j ∧ z.val (j+1)=z.val j)
    (length : supportBound W.card J (B.card+1)≤N) : Represented n := by
  obtain ⟨L,jl,le,hc⟩ := clean_interval (g:=cost W.card) (fun j => by unfold cost; omega)
    (c:=AllClean x y z) B (fun j _ => good j) length
  by_contra hn
  have high := small.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) jl)
  have t := window high hn h (by unfold cost; omega) le hc
    (S:=W) (fun j _ b => fixed j (b.trans_le le))
  exact lt_irrefl _ t

theorem budget_recover (small : |n|<2^J) (h : Precise n x y z N 0)
    (good : ∀ j<N, j∉B → AllClean x y z j)
    (acc : ∀ j≤N, j∉W → Precise n x y z j (Nat.sqrt j))
    (length : lengthBound (2*W.card) J (B.card+1)≤N) : Represented n := by
  obtain ⟨L,jl,le,hc⟩ := clean_interval (g:=fun j => cost (2*W.card) (stretch j))
    (fun j => by unfold cost stretch; omega) (c:=AllClean x y z) B
    (fun j _ => good j) length
  by_contra hn
  have high := small.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) jl)
  have t := surplus_window high hn h (by unfold cost; omega) le hc acc
  exact lt_irrefl _ t

theorem exact_iff_budget (n : ℤ) {J : ℕ} (small : |n|<2^J) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔
    ∃ (N : ℕ) (x y z : Short) (B W : Finset ℕ),
      lengthBound (2*W.card) J (B.card+1)≤N ∧ Precise n x y z N 0 ∧
      (∀ j<N, j∉B → AllClean x y z j) ∧
      (∀ j≤N, j∉W → Precise n x y z j (Nat.sqrt j)) := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    obtain ⟨A,hA⟩ := truncate_eq a
    obtain ⟨D,hD⟩ := truncate_eq b
    obtain ⟨E,hE⟩ := truncate_eq c
    let M := A+D+E
    let U := range M
    let N := lengthBound (2*U.card) J (U.card+1)+M
    have val (j : ℕ) (p : M≤j) : (truncate a).val j=a ∧
        (truncate b).val j=b ∧ (truncate c).val j=c :=
      ⟨hA _ (by unfold M at p; omega),hD _ (by unfold M at p; omega),hE _ (by unfold M at p; omega)⟩
    have hit (j r : ℕ) (p : M≤j) :
        Precise (a^3+b^3+c^3) (truncate a) (truncate b) (truncate c) j r := by
      obtain ⟨e,f,g⟩ := val j p
      unfold Precise
      rw [e,f,g,sub_self]
      exact dvd_zero _
    refine ⟨N,truncate a,truncate b,truncate c,U,U,Nat.le_add_right _ _,hit _ _ (Nat.le_add_left _ _),?_,?_⟩
    · intro j _ hj
      have p : M≤j := le_of_not_gt (fun e => hj (mem_range.mpr e))
      obtain ⟨e,f,g⟩ := val j p
      obtain ⟨e',f',g'⟩ := val (j+1) (by omega)
      exact ⟨Or.inl (e'.trans e.symm),Or.inl (f'.trans f.symm),Or.inl (g'.trans g.symm)⟩
    · exact fun j _ hj => hit _ _ (le_of_not_gt (fun e => hj (mem_range.mpr e)))
  · rintro ⟨N,x,y,z,B,W,len,h,g,a⟩
    obtain ⟨u,v,w,e⟩ := budget_recover small h g a len
    exact ⟨u,v,w,e.symm⟩

#print axioms support_recover
#print axioms budget_recover
#print axioms exact_iff_budget
end ThreeCubesResearch.XS.Binary
