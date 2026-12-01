import HeptagonalScales

namespace A336431

private def cores : List ℕ :=
  [1,2,4,6,8,12,16,18,20,24,28,30,32,36,40,42,48,54,56,60,64,66,72,78,80,84,88,90,96,100,104,112,120,128,140,150,160,162,204,220,260,272,304,340,342,364,368,380,464,476,510,580]
private lemma core_practical {p : ℕ} (hp : p ∈ cores) : Nat.IsPractical p := by
  have h1 : Nat.IsPractical 1 := by
    simpa using (A373687.practical_dyadic (a:=0) (t:=1) (by decide) (by decide))
  have step {v w : ℕ} (h : Nat.IsPractical v) (h0 : 0 < w) (hb : w ≤ sigma v + 1) :=
    A373687.practical_mul h h0 hb
  have h2 : Nat.IsPractical 2 := step (w:=2) h1 (by decide) (by decide +kernel)
  have h4 : Nat.IsPractical 4 := step (w:=2) h2 (by decide) (by decide +kernel)
  have h6 : Nat.IsPractical 6 := step (w:=3) h2 (by decide) (by decide +kernel)
  have h8 : Nat.IsPractical 8 := step (w:=4) h2 (by decide) (by decide +kernel)
  have h12 : Nat.IsPractical 12 := step (w:=3) h4 (by decide) (by decide +kernel)
  have h16 : Nat.IsPractical 16 := step (w:=4) h4 (by decide) (by decide +kernel)
  have h18 : Nat.IsPractical 18 := step (w:=3) h6 (by decide) (by decide +kernel)
  have h20 : Nat.IsPractical 20 := step (w:=5) h4 (by decide) (by decide +kernel)
  have h24 : Nat.IsPractical 24 := step (w:=6) h4 (by decide) (by decide +kernel)
  have h28 : Nat.IsPractical 28 := step (w:=7) h4 (by decide) (by decide +kernel)
  have h30 : Nat.IsPractical 30 := step (w:=5) h6 (by decide) (by decide +kernel)
  have h32 : Nat.IsPractical 32 := step (w:=8) h4 (by decide) (by decide +kernel)
  have h36 : Nat.IsPractical 36 := step (w:=6) h6 (by decide) (by decide +kernel)
  have h40 : Nat.IsPractical 40 := step (w:=5) h8 (by decide) (by decide +kernel)
  have h42 : Nat.IsPractical 42 := step (w:=7) h6 (by decide) (by decide +kernel)
  have h48 : Nat.IsPractical 48 := step (w:=8) h6 (by decide) (by decide +kernel)
  have h54 : Nat.IsPractical 54 := step (w:=9) h6 (by decide) (by decide +kernel)
  have h56 : Nat.IsPractical 56 := step (w:=7) h8 (by decide) (by decide +kernel)
  have h60 : Nat.IsPractical 60 := step (w:=10) h6 (by decide) (by decide +kernel)
  have h64 : Nat.IsPractical 64 := step (w:=8) h8 (by decide) (by decide +kernel)
  have h66 : Nat.IsPractical 66 := step (w:=11) h6 (by decide) (by decide +kernel)
  have h72 : Nat.IsPractical 72 := step (w:=12) h6 (by decide) (by decide +kernel)
  have h78 : Nat.IsPractical 78 := step (w:=13) h6 (by decide) (by decide +kernel)
  have h80 : Nat.IsPractical 80 := step (w:=10) h8 (by decide) (by decide +kernel)
  have h84 : Nat.IsPractical 84 := step (w:=7) h12 (by decide) (by decide +kernel)
  have h88 : Nat.IsPractical 88 := step (w:=11) h8 (by decide) (by decide +kernel)
  have h90 : Nat.IsPractical 90 := step (w:=5) h18 (by decide) (by decide +kernel)
  have h96 : Nat.IsPractical 96 := step (w:=12) h8 (by decide) (by decide +kernel)
  have h100 : Nat.IsPractical 100 := step (w:=5) h20 (by decide) (by decide +kernel)
  have h104 : Nat.IsPractical 104 := step (w:=13) h8 (by decide) (by decide +kernel)
  have h112 : Nat.IsPractical 112 := step (w:=14) h8 (by decide) (by decide +kernel)
  have h120 : Nat.IsPractical 120 := step (w:=15) h8 (by decide) (by decide +kernel)
  have h128 : Nat.IsPractical 128 := step (w:=16) h8 (by decide) (by decide +kernel)
  have h140 : Nat.IsPractical 140 := step (w:=7) h20 (by decide) (by decide +kernel)
  have h150 : Nat.IsPractical 150 := step (w:=5) h30 (by decide) (by decide +kernel)
  have h160 : Nat.IsPractical 160 := step (w:=10) h16 (by decide) (by decide +kernel)
  have h162 : Nat.IsPractical 162 := step (w:=9) h18 (by decide) (by decide +kernel)
  have h204 : Nat.IsPractical 204 := step (w:=17) h12 (by decide) (by decide +kernel)
  have h220 : Nat.IsPractical 220 := step (w:=11) h20 (by decide) (by decide +kernel)
  have h260 : Nat.IsPractical 260 := step (w:=13) h20 (by decide) (by decide +kernel)
  have h272 : Nat.IsPractical 272 := step (w:=17) h16 (by decide) (by decide +kernel)
  have h304 : Nat.IsPractical 304 := step (w:=19) h16 (by decide) (by decide +kernel)
  have h340 : Nat.IsPractical 340 := step (w:=17) h20 (by decide) (by decide +kernel)
  have h342 : Nat.IsPractical 342 := step (w:=19) h18 (by decide) (by decide +kernel)
  have h364 : Nat.IsPractical 364 := step (w:=13) h28 (by decide) (by decide +kernel)
  have h368 : Nat.IsPractical 368 := step (w:=23) h16 (by decide) (by decide +kernel)
  have h380 : Nat.IsPractical 380 := step (w:=19) h20 (by decide) (by decide +kernel)
  have h464 : Nat.IsPractical 464 := step (w:=29) h16 (by decide) (by decide +kernel)
  have h476 : Nat.IsPractical 476 := step (w:=17) h28 (by decide) (by decide +kernel)
  have h510 : Nat.IsPractical 510 := step (w:=17) h30 (by decide) (by decide +kernel)
  have h580 : Nat.IsPractical 580 := step (w:=29) h20 (by decide) (by decide +kernel)
  simp only [cores, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

/-- A family of practical multipliers sufficient for both witnesses in the finite range. -/
private def finiteSeeds : List (ℕ × ℕ) :=
  [(1,2),(2,2),(2,3),(2,4),(4,3),(4,4),(6,3),(4,5),(4,6),(4,7),(6,5),(4,8),
   (6,6),(8,5),(6,7),(6,8),(6,9),(8,7),(6,10),(8,8),(6,11),(6,12),(6,13),(8,10),
   (12,7),(8,11),(18,5),(8,12),(20,5),(8,13),(12,9),(8,14),(8,15),(8,16),(20,7),(12,12),
   (30,5),(12,13),(16,10),(18,9),(12,14),(16,11),(12,15),(28,7),(20,10),(12,17),(16,13),(30,7),
   (12,18),(20,11),(16,14),(12,19),(12,20),(16,16),(20,13),(12,22),(18,15),(16,17),(12,23),(20,14),
   (42,7),(12,25),(16,19),(28,11),(12,26),(16,20),(30,11),(12,28),(20,17),(18,19),(12,29),(16,22),
   (18,20),(28,13),(16,23),(18,21),(20,19),(28,14),(16,25),(16,26),(20,21),(20,22),(16,28),(18,25),
   (20,23),(42,11),(16,29),(28,17),(16,30),(18,27),(16,31),(20,25),(30,17),(16,32),(20,26),(18,30),
   (32,17),(20,28),(20,29),(20,30),(32,19),(28,22),(20,31),(20,32),(20,33),(20,34),(30,23),(24,29),
   (20,35),(32,22),(18,40),(28,26),(32,23),(20,37),(30,25),(20,38),(20,39),(20,40),(30,27),(20,41),
   (32,26),(20,42),(66,13),(20,43),(30,29),(40,22),(42,21),(24,37),(30,30),(40,23),(28,33),(32,29),
   (30,31),(24,39),(28,34),(24,40),(36,27),(28,35),(32,31),(40,25),(30,34),(32,32),(40,26),(28,38),
   (24,45),(32,34),(100,11),(30,37),(28,40),(24,47),(88,13),(40,29),(32,37),(24,50),(32,38),(30,41),
   (40,31),(28,45),(32,40),(28,46),(100,13),(32,41),(24,55),(30,45),(104,13),(40,34),(32,43),(30,46),
   (28,50),(32,44),(30,47),(24,60),(28,52),(32,46),(40,37),(48,31),(88,17),(30,50),(32,47),(40,38),
   (28,55),(30,52),(32,50),(30,54),(40,41),(30,55),(36,46),(32,52),(30,56),(32,53),(100,17),(66,26),
   (40,43),(56,31),(32,55),(32,56),(30,60),(40,46),(32,58),(40,47),(32,59),(100,19),(30,64),(88,22),
   (30,65),(32,61),(40,49),(104,19),(32,62),(54,37),(40,50),(30,67),(30,68),(32,64),(48,43),(40,52),
   (30,70),(54,39),(40,53),(30,72),(64,34),(42,52),(40,55),(40,56),(90,25),(56,41),(100,23),(42,55),
   (40,58),(40,59),(64,37),(40,60),(64,38),(40,61),(56,44),(40,62),(100,25),(36,70),(150,17),(40,64),
   (60,43),(40,65),(64,41),(40,66),(140,19),(40,67),(36,75),(40,68),(64,43),(40,69),(40,70),(60,47),
   (40,71),(36,79),(150,19),(220,13),(36,80),(100,29),(40,73),(42,70),(64,46),(40,74),(40,75),(104,29),
   (40,76),(78,39),(42,73),(40,77),(100,31),(42,74),(40,78),(56,56),(42,75),(40,79),(40,80),(140,23),
   (36,90),(40,82),(60,55),(42,79),(40,83),(64,52),(40,84),(64,53),(40,85),(40,86),(150,23),(56,62),
   (100,35),(40,88),(40,89),(40,90),(40,91),(80,46),(100,37),(220,17),(48,78),(150,25),(80,47),(66,57),
   (64,59),(88,43),(100,38),(48,80),(104,37),(60,65),(64,61),(56,70),(60,66),(42,95),(80,50),(54,75),
   (48,85),(100,41),(64,65),(220,19),(56,75),(48,88),(80,53),(56,76),(100,43),(140,31),(150,29),(64,68),
   (80,55),(56,79),(56,80),(60,75),(48,95),(88,52),(100,46),(272,17),(80,58),(150,31),(48,97),(100,47),
   (80,59),(364,13),(56,85),(104,46),(48,100),(88,55),(64,76),(80,61),(66,74),(100,49),(260,19),(66,75),
   (80,62),(56,89),(100,50),(48,105),(64,79),(220,23),(60,85),(88,58),(64,80),(48,107),(80,65),(64,82),
   (48,110),(100,53),(64,83),(56,95),(80,67),(54,100),(104,52),(64,85),(88,62),(100,55),(64,86),(48,115),
   (56,100),(66,85),(80,71),(60,95),(48,120),(304,19),(100,58),(56,104),(80,73),(64,92),(100,59),(80,74),
   (88,68),(48,125),(64,94),(90,67),(64,95),(100,61),(60,102),(56,110),(100,62),(64,97),(60,104),(88,71),
   (56,112),(60,105),(80,79),(204,31),(64,100),(56,115),(54,120),(56,116),(342,19),(80,82),(60,110),(80,83),
   (100,67),(56,120),(104,65),(60,113),(80,85),(220,31),(64,107),(140,49),(80,86),(60,115),(60,116),(104,67),
   (100,70),(64,110),(104,68),(60,118),(80,89),(60,120),(64,113),(80,91),(100,73),(60,122),(64,115),(100,74),
   (60,124),(60,125),(80,94),(64,118),(60,126),(80,95),(60,128),(64,121),(80,97),(66,118),(60,130),(80,98),
   (60,132),(64,124),(64,125),(60,134),(80,101),(60,135),(140,58),(64,127),(60,136),(64,128),(100,82),(80,103),
   (80,104),(60,140),(368,23),(80,106),(60,142),(104,82),(80,107),(100,86),(104,83),(60,144),(80,109),(380,23),
   (80,110),(104,85),(60,148),(100,89),(60,149),(80,112),(60,150),(80,113),(476,19),(128,71),(100,91),(60,152),
   (150,61),(84,109),(80,115),(80,116),(60,155),(88,106),(60,156),(100,94),(80,118),(80,119),(162,59),(60,160),
   (80,121),(80,122),(100,98),(90,109),(60,164),(80,124),(80,125),(60,168),(88,115),(80,127),(100,102),(80,128),
   (80,129),(90,115),(80,130),(80,131),(80,132),(100,106),(80,133),(120,89),(80,134),(72,150),(72,151),(80,136),
   (80,137),(112,98),(88,125),(80,138),(80,139),(80,140),(88,128),(80,141),(100,113),(80,142),(100,114),(80,143),
   (88,131),(340,34),(80,145),(80,146),(80,147),(100,118),(80,148),(80,149),(104,115),(80,150),(80,151),(120,101),
   (80,152),(100,122),(72,170),(80,154),(80,155),(78,160),(80,157),(72,175),(80,158),(80,159),(80,160),(80,161),
   (72,180),(100,130),(80,163),(80,164),(80,165),(80,166),(80,167),(100,134),(464,29),(80,169),(80,170),(128,107),
   (80,172),(80,173),(100,139),(80,175),(80,177),(100,142),(80,179),(80,180),(128,113),(80,181),(80,182),(100,146),
   (80,183),(80,184),(80,185),(128,116),(80,187),(100,150),(160,94),(368,41),(100,152),(96,160),(88,175),(100,156),
   (100,158),(510,31),(88,180),(100,160),(160,101),(112,145),(100,164),(90,184),(104,160),(84,200),(160,106),(120,142),
   (160,107),(100,172),(160,109),(120,146),(204,86),(100,176),(96,185),(100,179),(580,31),(90,200),(90,202),(100,184),
   (128,145),(128,146)]

def prefixPracticals : List ℕ := 1 :: finiteSeeds.map (fun (a,b) => a*b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma seeds_valid : finiteSeeds.all (fun (v,w) =>
    decide (v ∈ cores ∧ 0 < w ∧ w ≤ sigma v + 1)) = true := by decide +kernel

lemma prefix_practical {p : ℕ} (hp : p ∈ prefixPracticals) : 0 < p ∧ Nat.IsPractical p := by
  rcases List.mem_cons.mp hp with rfl|hm
  · exact ⟨by decide, core_practical (by decide)⟩
  obtain ⟨⟨v,w⟩,h,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hv, hw, hb⟩ := of_decide_eq_true (List.all_eq_true.mp seeds_valid (v,w) h)
  have hcv : cores.all (fun n => decide (0 < n)) = true := by decide
  exact ⟨Nat.mul_pos (of_decide_eq_true (List.all_eq_true.mp hcv v hv)) hw,
    A373687.practical_mul (core_practical hv) hw hb⟩

end A336431
