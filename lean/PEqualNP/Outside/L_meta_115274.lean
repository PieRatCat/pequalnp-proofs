import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115274

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def targetNum : ℕ :=
  (0xeac8e8c8 <<< 96) ||| (0xe8c8e8c8 <<< 64) ||| (0xeac8e8c8 <<< 32) ||| 0xe8c8e8c0

def targetFn (x : Fin 7 → Bool) : Bool :=
  Nat.testBit targetNum (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [9, 13]⟩,
    ⟨.and, [0, 14]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem witness_mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

theorem witness_size : witness.size = 11 := rfl

theorem inputVector (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i
  fin_cases i <;> rfl

theorem equalSeven {f g : (Fin 7 → Bool) → Bool}
    (h : ∀ a b c d e v w : Bool, f ![a, b, c, d, e, v, w] = g ![a, b, c, d, e, v, w]) : f = g := by
  funext x
  rw [inputVector x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetFn x := by
  have h : (fun x : Fin 7 → Bool => witness.eval (List.ofFn x)) = targetFn :=
    equalSeven (by decide +kernel)
  exact fun x => congrFun h x

def zeroGate (k : Fin 4) (a b : Bool) : Bool :=
  match k.val with
  | 0 => a && b
  | 1 => a || b
  | 2 => a && !b
  | _ => !a && b

section Generic
variable {α : Type} {β : Type}

def UC (G : Fin 4 → α → α → α) : ℕ → (α → Prop) → α → Prop
  | 0, S, f => S f
  | t + 1, S, f => UC G t S f ∨
      ∃ k a b, S a ∧ S b ∧ UC G t (fun w => w = G k a b ∨ S w) f

theorem UC_monoS (G : Fin 4 → α → α → α) :
    ∀ (t : ℕ) (S S' : α → Prop) (f : α), (∀ w, S w → S' w) → UC G t S f → UC G t S' f
  | 0, _, _, f, h, hu => h f hu
  | t + 1, S, S', f, h, hu => by
    rcases hu with hu | ⟨k, a, b, ha, hb, hu⟩
    · exact Or.inl (UC_monoS G t S S' f h hu)
    · exact Or.inr ⟨k, a, b, h a ha, h b hb,
        UC_monoS G t _ _ f (fun w hw => hw.imp id (h w)) hu⟩

theorem UC_le {G : Fin 4 → α → α → α} {t t' : ℕ} {S : α → Prop} {f : α}
    (h : t ≤ t') (hu : UC G t S f) : UC G t' S f := by
  induction h with
  | refl => exact hu
  | step _ ih => exact Or.inl ih

theorem UC_gate {G : Fin 4 → α → α → α} {t : ℕ} {S : α → Prop} {f : α}
    (k : Fin 4) (a b : α) (ha : S a) (hb : S b)
    (hu : UC G t (fun w => w = G k a b ∨ S w) f) : UC G (t + 1) S f :=
  Or.inr ⟨k, a, b, ha, hb, hu⟩

theorem UC_map {G : Fin 4 → α → α → α} {G' : Fin 4 → β → β → β} (e : α → β)
    (he : ∀ k a b, e (G k a b) = G' k (e a) (e b)) :
    ∀ (t : ℕ) (S : α → Prop) (S' : β → Prop) (f : α), (∀ w, S w → S' (e w)) →
      UC G t S f → UC G' t S' (e f)
  | 0, _, _, f, h, hu => h f hu
  | t + 1, S, S', f, h, hu => by
    rcases hu with hu | ⟨k, a, b, ha, hb, hu⟩
    · exact Or.inl (UC_map e he t S S' f h hu)
    · refine Or.inr ⟨k, e a, e b, h a ha, h b hb, UC_map e he t _ _ f ?_ hu⟩
      intro w hw
      rcases hw with rfl | hw
      · exact Or.inl (he k a b)
      · exact Or.inr (h w hw)

def TR (G : Fin 4 → α → α → α) (C : Fin 4 → α → α → Prop) (ys : List α) (t : ℕ)
    (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 ys →
    (∀ s xs zs, List.Perm xs zs → P s xs → P s zs) →
    (∀ s a b r (k : Fin 4) (u : ℕ), C k a b →
      P s (List.replicate (u + 1) (G k a b) ++ r) → P (s + 1) (a :: b :: r)) →
    P t ws

section Run
variable {G : Fin 4 → α → α → α} {C : Fin 4 → α → α → Prop} {ys : List α}

theorem TR.done : TR G C ys 0 ys := fun _ d _ _ => d

theorem TR.perm {s : ℕ} {xs zs : List α} (p : List.Perm xs zs) (h : TR G C ys s xs) :
    TR G C ys s zs := fun P d q st => q s xs zs p (h P d q st)

theorem TR.step {s : ℕ} {a b : α} {r : List α} (k : Fin 4) (u : ℕ) (hc : C k a b)
    (h : TR G C ys s (List.replicate (u + 1) (G k a b) ++ r)) :
    TR G C ys (s + 1) (a :: b :: r) := fun P d q st => st s a b r k u hc (h P d q st)

theorem TR.ind {P : ℕ → List α → Prop} {t : ℕ} {ws : List α} (h : TR G C ys t ws)
    (d : P 0 ys)
    (p : ∀ s xs zs, List.Perm xs zs → TR G C ys s xs → P s xs → P s zs)
    (st : ∀ s a b r (k : Fin 4) (u : ℕ), C k a b →
      TR G C ys s (List.replicate (u + 1) (G k a b) ++ r) →
      P s (List.replicate (u + 1) (G k a b) ++ r) → P (s + 1) (a :: b :: r)) : P t ws :=
  (h (fun s xs => TR G C ys s xs ∧ P s xs) ⟨TR.done, d⟩
    (fun s xs zs hp hx => ⟨TR.perm hp hx.1, p s xs zs hp hx.1 hx.2⟩)
    (fun s a b r k u hc hx => ⟨TR.step k u hc hx.1, st s a b r k u hc hx.1 hx.2⟩)).2

theorem TR.len {t : ℕ} {ws : List α} (h : TR G C ys t ws) : ws.length ≤ t + ys.length := by
  refine TR.ind (P := fun t ws => ws.length ≤ t + ys.length) h (by simp) ?_ ?_
  · intro s xs zs hp _ ih
    rw [← hp.length_eq]; exact ih
  · intro s a b r k u _ _ ih
    simp only [List.length_append, List.length_replicate, List.length_cons] at ih ⊢
    omega

theorem TR.monoC {C' : Fin 4 → α → α → Prop} (hC : ∀ k a b, C k a b → C' k a b) {t : ℕ}
    {ws : List α} (h : TR G C ys t ws) : TR G C' ys t ws :=
  TR.ind (P := fun t ws => TR G C' ys t ws) h TR.done (fun _ _ _ hp _ ih => TR.perm hp ih)
    (fun _ _ _ _ k u hc _ ih => TR.step k u (hC _ _ _ hc) ih)

end Run

def strictC (G : Fin 4 → α → α → α) (z : α) (I : α → Prop) :
    Fin 4 → α → α → Prop :=
  fun k a b => I a ∧ I b ∧ a ≠ b ∧ G k a b ≠ a ∧ G k a b ≠ b ∧ G k a b ≠ z

theorem normalize [DecidableEq α] (G : Fin 4 → α → α → α) (z : α)
    (I : α → Prop) (hI : ∀ k a b, I a → I b → I (G k a b))
    (hz1 : ∀ k b, G k z b = z ∨ G k z b = b) (hz2 : ∀ k a, G k a z = z ∨ G k a z = a)
    (hd : ∀ k a, G k a a = z ∨ G k a a = a) :
    ∀ (t : ℕ) (S : α → Prop) (f : α), (∀ w, S w → I w) → f ≠ z → UC G t S f →
      ∃ t', t' ≤ t ∧ ∃ ws : List α, (∀ w ∈ ws, S w ∧ w ≠ z) ∧
        TR G (strictC G z I) [f] t' ws
  | 0, S, f, _, hf, hu => ⟨0, le_rfl, [f], by simpa using ⟨hu, hf⟩, TR.done⟩
  | t + 1, S, f, hS, hf, hu => by
    rcases hu with hu | ⟨k, a, b, ha, hb, hu⟩
    · obtain ⟨t', ht, ws, hws, hr⟩ := normalize G z I hI hz1 hz2 hd t S f hS hf hu
      exact ⟨t', by omega, ws, hws, hr⟩
    · obtain ⟨t', ht, ws, hws, hr⟩ := normalize G z I hI hz1 hz2 hd t _ f (by
        rintro w (rfl | hw)
        · exact hI k a b (hS a ha) (hS b hb)
        · exact hS w hw) hf hu
      by_cases hg : S (G k a b)
      · refine ⟨t', by omega, ws, fun w hw => ⟨?_, (hws w hw).2⟩, hr⟩
        rcases (hws w hw).1 with rfl | h
        · exact hg
        · exact h
      by_cases hc : G k a b ∈ ws
      · have hgz : G k a b ≠ z := (hws _ hc).2
        have hga : G k a b ≠ a := fun h => hg (by rw [h]; exact ha)
        have hgb : G k a b ≠ b := fun h => hg (by rw [h]; exact hb)
        have hab : a ≠ b := by
          rintro rfl
          rcases hd k a with h | h
          · exact hgz h
          · exact hga h
        have haz : a ≠ z := by
          rintro rfl
          rcases hz1 k b with h | h
          · exact hgz h
          · exact hgb h
        have hbz : b ≠ z := by
          rintro rfl
          rcases hz2 k a with h | h
          · exact hgz h
          · exact hga h
        obtain ⟨u, hu1⟩ : ∃ u, List.count (G k a b) ws = u + 1 :=
          ⟨List.count (G k a b) ws - 1, by have := List.count_pos_iff.2 hc; omega⟩
        have hperm : ws.Perm (List.replicate (u + 1) (G k a b) ++ ws.filter (· ≠ G k a b)) := by
          rw [← hu1, ← List.filter_eq]
          have := List.filter_append_perm (fun x => decide (x = G k a b)) ws
          refine this.symm.trans ?_
          simp
        refine ⟨t' + 1, by omega, a :: b :: ws.filter (· ≠ G k a b), ?_,
          TR.step k u ⟨hS a ha, hS b hb, hab, hga, hgb, hgz⟩ (TR.perm hperm hr)⟩
        intro w hw
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hw
        rcases hw with rfl | rfl | ⟨hw, hne⟩
        · exact ⟨ha, haz⟩
        · exact ⟨hb, hbz⟩
        · rcases (hws w hw).1 with h | h
          · exact absurd h hne
          · exact ⟨h, (hws w hw).2⟩
      · refine ⟨t', by omega, ws, fun w hw => ⟨?_, (hws w hw).2⟩, hr⟩
        rcases (hws w hw).1 with rfl | h
        · exact absurd hw hc
        · exact h

theorem TR.map {G : Fin 4 → α → α → α} {G' : Fin 4 → β → β → β} {C : Fin 4 → α → α → Prop}
    {C' : Fin 4 → β → β → Prop} (e : α → β) (he : ∀ k a b, e (G k a b) = G' k (e a) (e b))
    (hC : ∀ k a b, C k a b → C' k (e a) (e b)) {ys : List α} {t : ℕ} {ws : List α}
    (h : TR G C ys t ws) : TR G' C' (ys.map e) t (ws.map e) := by
  refine TR.ind (P := fun t ws => TR G' C' (ys.map e) t (ws.map e)) h TR.done
    (fun _ _ _ hp _ ih => TR.perm (hp.map e) ih) ?_
  intro s a b r k u hc _ ih
  rw [List.map_append, List.map_replicate, he] at ih
  exact TR.step k u (hC _ _ _ hc) ih

end Generic

abbrev BF := (Fin 7 → Bool) → Bool

def gF (k : Fin 4) (a b : BF) : BF := fun x => zeroGate k (a x) (b x)

def var (i : Fin 7) : BF := fun x => x i

def zF : BF := fun _ => false

theorem gF_zero_left (k : Fin 4) (b : BF) : gF k zF b = zF ∨ gF k zF b = b := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_right (k : Fin 4) (a : BF) : gF k a zF = zF ∨ gF k a zF = a := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_self (k : Fin 4) (a : BF) : gF k a a = zF ∨ gF k a a = a := by
  fin_cases k
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_zero (k : Fin 4) : gF k zF zF = zF := by
  fin_cases k <;> exact funext fun x => by simp [gF, zF, zeroGate]

def ori (w : BF) : BF := fun x => xor (w x) (w fun _ => false)

theorem ori_zero : ori zF = zF := funext fun x => by simp [ori, zF]

theorem ori_true : ori (fun _ => true) = zF := funext fun x => by simp [ori, zF]

theorem ori_not (a : BF) : ori (fun x => !a x) = ori a :=
  funext fun x => by
    simp only [ori]
    cases a x <;> cases a (fun _ => false) <;> rfl

theorem ori_zp {w : BF} (h : w (fun _ => false) = false) : ori w = w :=
  funext fun x => by simp [ori, h]

theorem ori_gate4 (k : Fin 4) (a b : BF) :
    ∃ k' : Fin 4, ori (gF k a b) = gF k' (ori a) (ori b) := by
  fin_cases k
  · cases hu : a (fun _ => false) <;> cases hv : b (fun _ => false)
    · exact ⟨0, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨2, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨3, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨1, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
  · cases hu : a (fun _ => false) <;> cases hv : b (fun _ => false)
    · exact ⟨1, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨3, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨2, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨0, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
  · cases hu : a (fun _ => false) <;> cases hv : b (fun _ => false)
    · exact ⟨2, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨0, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨1, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨3, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
  · cases hu : a (fun _ => false) <;> cases hv : b (fun _ => false)
    · exact ⟨3, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨1, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨0, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩
    · exact ⟨2, funext fun x => by cases a x <;> cases b x <;> simp [ori, gF, zeroGate, hu, hv]⟩

def gv (g : Gate) (W : List BF) : BF :=
  fun x => g.op.eval (g.inputs.map fun i => (W.getD i zF) x)

def wiresF : List Gate → List BF → List BF
  | [], W => W
  | g :: gs, W => wiresF gs (W ++ [gv g W])

theorem getD_map_x (W : List BF) (i : ℕ) (x : Fin 7 → Bool) :
    (W.map fun w => w x).getD i false = (W.getD i zF) x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> rfl

theorem wires_eq (x : Fin 7 → Bool) : ∀ (gs : List Gate) (W : List BF),
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (W.map fun w => w x) = (wiresF gs W).map fun w => w x
  | [], W => rfl
  | g :: gs, W => by
    simp only [List.foldl_cons, wiresF]
    rw [← wires_eq x gs (W ++ [gv g W])]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, gv, getD_map_x]

theorem getD_mem (W : List BF) (i : ℕ) : W.getD i zF ∈ W ∨ W.getD i zF = zF := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : W[i]? with _ | a
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

theorem gate_form (g : Gate) (W : List BF)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) :
    gv g W = zF ∨ gv g W = (fun _ => true) ∨
    (∃ a, (a ∈ W ∨ a = zF) ∧ gv g W = a) ∨
    (∃ a, (a ∈ W ∨ a = zF) ∧ gv g W = fun x => !a x) ∨
    (∃ k a b, (a ∈ W ∨ a = zF) ∧ (b ∈ W ∨ b = zF) ∧ gv g W = gF k a b) := by
  rcases g with ⟨op, ins⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨l, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inl (funext fun x => by simp [gv, GateOp.eval]))
    · exact Or.inl (funext fun x => by simp [gv, GateOp.eval, zF])
    · exact Or.inr (Or.inl (funext fun x => by simp [gv, GateOp.eval]))
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨W.getD i zF, getD_mem W i,
        funext fun x => by simp [gv, GateOp.eval]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨W.getD i zF, getD_mem W i,
        funext fun x => by simp [gv, GateOp.eval]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨W.getD i zF, getD_mem W i,
        funext fun x => by simp [gv, GateOp.eval]⟩)))
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, W.getD i zF, W.getD j zF,
        getD_mem W i, getD_mem W j, funext fun x => by simp [gv, GateOp.eval, gF, zeroGate]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, W.getD i zF, W.getD j zF,
        getD_mem W i, getD_mem W j, funext fun x => by simp [gv, GateOp.eval, gF, zeroGate]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨W.getD i zF, getD_mem W i,
        funext fun x => by simp [gv, GateOp.eval]⟩)))
  · simp at hl

abbrev GOK (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem ori_key (g : Gate) (W : List BF) (S : BF → Prop)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (hW : ∀ w ∈ W, ori w = zF ∨ S (ori w)) :
    (ori (gv g W) = zF ∨ S (ori (gv g W))) ∨
      ∃ k a b, S a ∧ S b ∧ ori (gv g W) = gF k a b := by
  have hWz : ∀ a, (a ∈ W ∨ a = zF) → ori a = zF ∨ S (ori a) := by
    rintro a (h | rfl)
    · exact hW a h
    · exact Or.inl ori_zero
  rcases gate_form g W hop hl with h | h | ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨k, a, b, ha, hb, h⟩
  · rw [h]; exact Or.inl (Or.inl ori_zero)
  · rw [h]; exact Or.inl (Or.inl ori_true)
  · rw [h]; exact Or.inl (hWz a ha)
  · rw [h, ori_not]; exact Or.inl (hWz a ha)
  · obtain ⟨k', hk'⟩ := ori_gate4 k a b
    rw [h, hk']
    rcases hWz a ha with ha1 | ha1
    · rw [ha1]
      rcases gF_zero_left k' (ori b) with e | e
      · rw [e]; exact Or.inl (Or.inl rfl)
      · rw [e]; exact Or.inl (hWz b hb)
    rcases hWz b hb with hb1 | hb1
    · rw [hb1]
      rcases gF_zero_right k' (ori a) with e | e
      · rw [e]; exact Or.inl (Or.inl rfl)
      · rw [e]; exact Or.inl (Or.inr ha1)
    exact Or.inr ⟨k', ori a, ori b, ha1, hb1, rfl⟩

def isNot : GateOp → Bool
  | .not => true
  | _ => false

theorem isNot_true (op : GateOp) : isNot op = true ↔ op = GateOp.not := by
  cases op <;> simp [isNot]

def countBinary : List Gate → ℕ
  | [] => 0
  | g :: gs => countBinary gs + if isNot g.op then 0 else 1

theorem countBinary_le (gs : List Gate) : countBinary gs ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [countBinary, List.length_cons]
    split <;> omega

theorem countBinary_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = GateOp.not) :
    countBinary gs < gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    obtain ⟨a, ha, he⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · have hb := countBinary_le gs
      simp [countBinary, he, isNot, Nat.lt_succ_of_le hb]
    · have hb := ih ⟨a, ha, he⟩
      simp only [countBinary, List.length_cons]
      split <;> omega

theorem not_key (g : Gate) (W : List BF) (S : BF → Prop) (hop : g.op = GateOp.not)
    (hW : ∀ w ∈ W, ori w = zF ∨ S (ori w)) :
    ori (gv g W) = zF ∨ S (ori (gv g W)) := by
  obtain ⟨op, ins⟩ := g
  change op = GateOp.not at hop
  subst op
  cases ins with
  | nil => exact Or.inl ori_true
  | cons i rest =>
    have he : gv ⟨GateOp.not, i :: rest⟩ W = fun x => !(W.getD i zF) x := rfl
    rw [he, ori_not]
    rcases getD_mem W i with h | h
    · exact hW _ h
    · rw [h]; exact Or.inl ori_zero

theorem trans_binary : ∀ (gs : List Gate) (W : List BF) (S : BF → Prop), GOK gs →
    (∀ w ∈ W, ori w = zF ∨ S (ori w)) → ∀ o : ℕ,
    ori ((wiresF gs W).getD o zF) = zF ∨
      UC gF (countBinary gs) S (ori ((wiresF gs W).getD o zF))
  | [], W, S, _, hw, o => by
    rcases getD_mem W o with h | h
    · exact hw _ h
    · rw [wiresF, h]; exact Or.inl ori_zero
  | g :: gs, W, S, hg, hw, o => by
    have hg1 := hg g (by simp)
    have hg2 : GOK gs := fun g' h => hg g' (by simp [h])
    have free (h : ori (gv g W) = zF ∨ S (ori (gv g W))) :=
      trans_binary gs (W ++ [gv g W]) S hg2 (by
        intro w hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hw w hm
        · rw [List.mem_singleton.1 hm]; exact h) o
    simp only [wiresF, countBinary]
    by_cases hn : g.op = GateOp.not
    · simpa [hn, isNot] using free (not_key g W S hn hw)
    · rw [if_neg (fun ht => hn ((isNot_true g.op).1 ht))]
      rcases ori_key g W S hg1.1 hg1.2 hw with h | ⟨k, a, b, ha, hb, h⟩
      · exact (free h).imp id (UC_le (Nat.le_succ _))
      · have next := trans_binary gs (W ++ [gv g W]) (fun w => w = gF k a b ∨ S w) hg2 (by
          intro w hm
          rcases List.mem_append.1 hm with hm | hm
          · exact (hw w hm).imp id Or.inr
          · rw [List.mem_singleton.1 hm]; exact Or.inr (Or.inl h)) o
        exact next.imp id (UC_gate k a b ha hb)

theorem TRF_det {C : Fin 4 → BF → BF → Prop} {ys : List BF} {s : ℕ} {ws : List BF}
    (h : TR gF C ys s ws) (x x' : Fin 7 → Bool) :
    (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x' := by
  refine TR.ind (P := fun _ ws => (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x') h
    (fun h => h) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      show zeroGate k (a x) (b x) = zeroGate k (a x') (b x')
      rw [hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

def dcountE (e : BF → BF) (ws : List BF) : ℕ := ws.countP fun w => decide (e w = zF)

theorem dcountE_cons (e : BF → BF) (a : BF) (l : List BF) :
    dcountE e (a :: l) = dcountE e l + if e a = zF then 1 else 0 := by
  simp [dcountE, List.countP_cons]

theorem dcountE_rep (e : BF → BF) (n : ℕ) (g : BF) (r : List BF) :
    dcountE e (List.replicate n g ++ r) = (if e g = zF then n else 0) + dcountE e r := by
  simp only [dcountE, List.countP_append, List.countP_replicate]
  split_ifs <;> simp_all

theorem pot_dead_gen (e : BF → BF)
    (he_gate : ∀ k a b, ∃ k' : Fin 4, e (gF k a b) = gF k' (e a) (e b))
    {F : BF} (hF : e F ≠ zF) {s : ℕ} {ws : List BF}
    (h : TR gF (fun _ _ _ => True) [F] s ws) :
    dcountE e ws ≤ s ∧ ∀ S : BF → Prop, (∀ w ∈ ws, e w ≠ zF → S (e w)) →
      UC gF (s - dcountE e ws) S (e F) := by
  refine TR.ind (P := fun s ws => dcountE e ws ≤ s ∧ ∀ S : BF → Prop,
    (∀ w ∈ ws, e w ≠ zF → S (e w)) → UC gF (s - dcountE e ws) S (e F)) h ?_ ?_ ?_
  · refine ⟨by simp [dcountE, hF], fun S hS => ?_⟩
    have : dcountE e [F] = 0 := by simp [dcountE, hF]
    rw [this]
    exact hS F (by simp) hF
  · intro s xs zs hp _ ih
    have hc : dcountE e zs = dcountE e xs := (hp.countP_eq _).symm
    rw [hc]
    exact ⟨ih.1, fun S hS => ih.2 S fun w hw => hS w (hp.mem_iff.1 hw)⟩
  · intro s a b r k u _ _ ih
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨k', hg⟩ := he_gate k a b
    rw [dcountE_rep] at ih1 ih2
    rw [dcountE_cons, dcountE_cons]
    have hmem : ∀ (S : BF → Prop), (∀ w ∈ a :: b :: r, e w ≠ zF → S (e w)) →
        ∀ w ∈ r, e w ≠ zF → S (e w) := fun S hS w hw => hS w (by simp [hw])
    by_cases ha : e a = zF <;> by_cases hb : e b = zF
    · have hgz : e (gF k a b) = zF := by rw [hg, ha, hb, gF_zero_zero]
      simp only [hgz, ha, hb, ite_true] at ih1 ih2 ⊢
      refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
      intro w hw hwz
      rcases List.mem_append.1 hw with hw | hw
      · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
      · exact hmem S hS w hw hwz
    · by_cases hgz : e (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hgb : e (gF k a b) = e b := by
          rcases gF_zero_left k' (e b) with h | h
          · exact absurd (by rw [hg, ha, h]) hgz
          · rw [hg, ha, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgb]
          exact hS b (by simp) hb
        · exact hmem S hS w hw hwz
    · by_cases hgz : e (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hga : e (gF k a b) = e a := by
          rcases gF_zero_right k' (e a) with h | h
          · exact absurd (by rw [hg, hb, h]) hgz
          · rw [hg, hb, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hga]
          exact hS a (by simp) ha
        · exact hmem S hS w hw hwz
    · by_cases hgz : e (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · simp only [hgz, ha, hb, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => ?_⟩
        have h1 := ih2 (fun w => w = gF k' (e a) (e b) ∨ S w) (by
          intro w hw hwz
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (by rw [List.eq_of_mem_replicate hw, hg])
          · exact Or.inr (hmem S hS w hw hwz))
        have h2 := UC_gate k' (e a) (e b) (hS a (by simp) ha) (hS b (by simp) hb) h1
        exact UC_le (by omega) h2

def rst0 (p : Fin 7) (a : BF) : BF := fun x => a (Function.update x p false)

def rst1 (p : Fin 7) (a : BF) : BF := ori (fun x => a (Function.update x p true))

theorem rst0_var_self (p : Fin 7) : rst0 p (var p) = zF :=
  funext fun x => by simp [rst0, var, zF]

theorem rst0_var_ne {i p : Fin 7} (h : i ≠ p) : rst0 p (var i) = var i :=
  funext fun x => by simp [rst0, var, Function.update_of_ne h]

theorem rst1_var_self (p : Fin 7) : rst1 p (var p) = zF := by
  have : (fun x : Fin 7 → Bool => var p (Function.update x p true)) = fun _ => true :=
    funext fun x => by simp [var]
  rw [rst1, this, ori_true]

theorem rst1_var_ne {i p : Fin 7} (h : i ≠ p) : rst1 p (var i) = var i := by
  have : (fun x : Fin 7 → Bool => var i (Function.update x p true)) = var i :=
    funext fun x => by simp [var, Function.update_of_ne h]
  rw [rst1, this]
  exact ori_zp rfl

theorem rst0_gate (p : Fin 7) (k : Fin 4) (a b : BF) :
    ∃ k' : Fin 4, rst0 p (gF k a b) = gF k' (rst0 p a) (rst0 p b) :=
  ⟨k, rfl⟩

theorem rst1_gate (p : Fin 7) (k : Fin 4) (a b : BF) :
    ∃ k' : Fin 4, rst1 p (gF k a b) = gF k' (rst1 p a) (rst1 p b) :=
  ori_gate4 k (fun x => a (Function.update x p true)) (fun x => b (Function.update x p true))

def sourceVars (xs : Finset (Fin 7)) (f : BF) : Prop := ∃ i ∈ xs, f = var i

theorem remove_var0 (F : BF) (p : Fin 7) (xs : Finset (Fin 7)) (s : ℕ)
    (hd : ∃ x, rst0 p F x ≠ F x) (hn : rst0 p F ≠ zF)
    (h : UC gF s (sourceVars xs) F) :
    ∃ t, t + 1 ≤ s ∧ UC gF t (sourceVars (xs.erase p)) (rst0 p F) := by
  have hf : F ≠ zF := fun e => hn (by rw [e]; rfl)
  obtain ⟨k, hk, ws, hws, run⟩ := normalize gF zF (fun _ => True)
    (fun _ _ _ _ _ => trivial) gF_zero_left gF_zero_right gF_self
    s (sourceVars xs) F (fun _ _ => trivial) hf h
  have hp : var p ∈ ws := by
    by_contra hmiss
    obtain ⟨x, hx⟩ := hd
    apply hx
    exact TRF_det run (Function.update x p false) x (by
      intro w hw
      obtain ⟨i, _, rfl⟩ := (hws w hw).1
      have hi : i ≠ p := fun e => hmiss (e ▸ hw)
      exact Function.update_of_ne hi false x) F (by simp)
  have hc : 1 ≤ dcountE (rst0 p) ws := by
    apply Nat.succ_le_of_lt
    unfold dcountE
    exact List.countP_pos_iff.2 ⟨var p, hp, by simp [rst0_var_self]⟩
  have dr := pot_dead_gen (rst0 p) (rst0_gate p) hn (TR.monoC (fun _ _ _ _ => trivial) run)
  refine ⟨k - dcountE (rst0 p) ws, by omega, dr.2 (sourceVars (xs.erase p)) ?_⟩
  intro w hw hz
  obtain ⟨i, hi, rfl⟩ := (hws w hw).1
  have hne : i ≠ p := fun e => hz (e ▸ rst0_var_self p)
  exact ⟨i, Finset.mem_erase.2 ⟨hne, hi⟩, rst0_var_ne hne⟩

theorem remove_var1 (F : BF) (p : Fin 7) (xs : Finset (Fin 7)) (s : ℕ)
    (hd : ∃ x, F (Function.update x p true) ≠ F x) (hn : rst1 p F ≠ zF)
    (h : UC gF s (sourceVars xs) F) :
    ∃ t, t + 1 ≤ s ∧ UC gF t (sourceVars (xs.erase p)) (rst1 p F) := by
  have hf : F ≠ zF := fun e => hn (by rw [e]; exact ori_zero)
  obtain ⟨k, hk, ws, hws, run⟩ := normalize gF zF (fun _ => True)
    (fun _ _ _ _ _ => trivial) gF_zero_left gF_zero_right gF_self
    s (sourceVars xs) F (fun _ _ => trivial) hf h
  have hp : var p ∈ ws := by
    by_contra hmiss
    obtain ⟨x, hx⟩ := hd
    apply hx
    exact TRF_det run (Function.update x p true) x (by
      intro w hw
      obtain ⟨i, _, rfl⟩ := (hws w hw).1
      have hi : i ≠ p := fun e => hmiss (e ▸ hw)
      exact Function.update_of_ne hi true x) F (by simp)
  have hc : 1 ≤ dcountE (rst1 p) ws := by
    apply Nat.succ_le_of_lt
    unfold dcountE
    exact List.countP_pos_iff.2 ⟨var p, hp, by simp [rst1_var_self]⟩
  have dr := pot_dead_gen (rst1 p) (rst1_gate p) hn (TR.monoC (fun _ _ _ _ => trivial) run)
  refine ⟨k - dcountE (rst1 p) ws, by omega, dr.2 (sourceVars (xs.erase p)) ?_⟩
  intro w hw hz
  obtain ⟨i, hi, rfl⟩ := (hws w hw).1
  have hne : i ≠ p := fun e => hz (e ▸ rst1_var_self p)
  exact ⟨i, Finset.mem_erase.2 ⟨hne, hi⟩, rst1_var_ne hne⟩

def gM (k a b : ℕ) : ℕ :=
  match k with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)

def gN (k : Fin 4) (a b : ℕ) : ℕ := gM k.val a b

theorem gN_testBit (k : Fin 4) (a b i : ℕ) :
    (gN k a b).testBit i = zeroGate k (a.testBit i) (b.testBit i) := by
  fin_cases k <;>
    simp [gN, gM, zeroGate, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem gN_zero_left (k : Fin 4) (b : ℕ) : gN k 0 b = 0 ∨ gN k 0 b = b := by
  fin_cases k <;> simp [gN, gM]

theorem gN_zero_right (k : Fin 4) (a : ℕ) : gN k a 0 = 0 ∨ gN k a 0 = a := by
  fin_cases k <;> simp [gN, gM]

theorem gN_self (k : Fin 4) (a : ℕ) : gN k a a = 0 ∨ gN k a a = a := by
  fin_cases k <;> simp [gN, gM]

theorem gN_lt_pow {m : ℕ} (k : Fin 4) (a b : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    gN k a b < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit (n := m)
  intro i hi
  have hp : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  rw [gN_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]
  fin_cases k <;> rfl

theorem gM_swap (k a b : ℕ) (hk : k < 4) :
    ∃ k', k' < 4 ∧ gM k' b a = gM k a b := by
  interval_cases k
  · exact ⟨0, by omega, by simp [gM, Nat.and_comm]⟩
  · exact ⟨1, by omega, by simp [gM, Nat.or_comm]⟩
  · exact ⟨3, by omega, by simp [gM, Nat.and_comm]⟩
  · exact ⟨2, by omega, by simp [gM, Nat.and_comm]⟩

def enc {ρ : Type} (w : ρ → Bool) : List ρ → ℕ
  | [] => 0
  | p :: t => Nat.bit (w p) (enc w t)

theorem enc_testBit {ρ : Type} (w : ρ → Bool) : ∀ (l : List ρ) (j : ℕ),
    (enc w l).testBit j = (l.map w).getD j false
  | [], j => by simp [enc]
  | p :: t, 0 => by simp [enc]
  | p :: t, j + 1 => by simp [enc, Nat.testBit_bit_succ, enc_testBit w t j]

theorem enc_gate {ρ : Type} (k : Fin 4) (a b : ρ → Bool) (l : List ρ) :
    enc (fun r => zeroGate k (a r) (b r)) l = gN k (enc a l) (enc b l) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [gN_testBit, enc_testBit, enc_testBit, enc_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    fin_cases k <;> rfl

theorem enc_lt {ρ : Type} (w : ρ → Bool) (l : List ρ) : enc w l < 2 ^ l.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [enc_testBit, List.getD_eq_default _ _ (by simp; omega)]

def sgN (mask p t : ℕ) : ℕ := if t.testBit p then t ^^^ mask else t

def covBN (target : ℕ) (f : ℕ → ℕ) (ws : List ℕ) : Bool :=
  ws.foldl (fun acc t => acc ||| f t) 0 &&& target == target

def covN (target mask n0 : ℕ) (ws : List ℕ) : Bool :=
  covBN target id ws && (List.range n0).all fun p => covBN target (sgN mask p) ws

theorem fold_bit (f : ℕ → ℕ) (i : ℕ) : ∀ (ws : List ℕ) (a : ℕ),
    (ws.foldl (fun acc t => acc ||| f t) a).testBit i =
      (a.testBit i || ws.any fun t => (f t).testBit i)
  | [], a => by simp
  | t :: ws, a => by
    rw [List.foldl_cons, fold_bit f i ws, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem covBN_iff (target : ℕ) (f : ℕ → ℕ) (ws : List ℕ) :
    covBN target f ws = true ↔
      ∀ i, target.testBit i = true → ∃ t ∈ ws, (f t).testBit i = true := by
  unfold covBN
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have h1 := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.and_true, fold_bit, Nat.zero_testBit, Bool.false_or,
      List.any_eq_true] at h1
    exact h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : target.testBit i
    · simp
    · rw [Bool.and_true, fold_bit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
      exact h i hi

theorem sgN_bit (nb target p t i : ℕ) (ht : target < 2 ^ nb) (hi : target.testBit i = true) :
    (sgN (2 ^ nb - 1) p t).testBit i = (t.testBit i != t.testBit p) := by
  have hlt : i < nb := by
    by_contra hc
    have h2 : target < 2 ^ i := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc))
    rw [Nat.testBit_lt_two_pow h2] at hi
    exact Bool.noConfusion hi
  have hm : (2 ^ nb - 1).testBit i = true := by
    simp [Nat.testBit_two_pow_sub_one, hlt]
  unfold sgN
  split_ifs with hp
  · rw [Nat.testBit_xor, hm, hp]
  · have hpf : t.testBit p = false := Bool.eq_false_iff.2 hp
    rw [hpf]
    cases t.testBit i <;> rfl

theorem covN_perm {target mask n0 : ℕ} {xs zs : List ℕ} (hp : xs.Perm zs)
    (h : covN target mask n0 xs = true) : covN target mask n0 zs = true := by
  simp only [covN, Bool.and_eq_true, List.all_eq_true, covBN_iff] at h ⊢
  refine ⟨fun i hi => let ⟨t, ht, h3⟩ := h.1 i hi; ⟨t, hp.mem_iff.1 ht, h3⟩,
    fun p hp' i hi => let ⟨t, ht, h3⟩ := h.2 p hp' i hi; ⟨t, hp.mem_iff.1 ht, h3⟩⟩

def stepKey (a b k : ℕ) : ℕ := (a * 131072 + b) * 4 + k

def keyBound : ℕ := 2 ^ 36

theorem stepKey_lt {a b k : ℕ} (ha : a < 131072) (hb : b < 131072) (hk : k < 4) :
    stepKey a b k < keyBound := by
  unfold stepKey keyBound
  omega

def ValidSteps (target : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → List ℕ → Prop
  | [], ws => ws.Perm [target]
  | (a, b, k, u) :: rest, ws =>
    a < 131072 ∧ b < 131072 ∧ a < b ∧ k < 4 ∧
    gM k a b ≠ 0 ∧ gM k a b ≠ a ∧ gM k a b ≠ b ∧
    ∃ r, ws.Perm (a :: b :: r) ∧
      ValidSteps target rest (List.replicate (u + 1) (gM k a b) ++ r)

theorem validSteps_perm {target : ℕ} {steps : List (ℕ × ℕ × ℕ × ℕ)} {xs zs : List ℕ}
    (hp : xs.Perm zs) (h : ValidSteps target steps xs) : ValidSteps target steps zs := by
  cases steps with
  | nil => exact hp.symm.trans h
  | cons st rest =>
    rcases st with ⟨a, b, k, u⟩
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, r, hr, hv⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, r, hp.symm.trans hr, hv⟩

theorem validSteps_len {target : ℕ} : ∀ (steps : List (ℕ × ℕ × ℕ × ℕ)) (ws : List ℕ),
    ValidSteps target steps ws → ws.length ≤ steps.length + 1
  | [], ws, h => by rw [h.length_eq]; simp
  | (a, b, k, u) :: rest, ws, h => by
    rcases h with ⟨_, _, _, _, _, _, _, r, hr, hv⟩
    have ih := validSteps_len rest _ hv
    rw [hr.length_eq]
    simp only [List.length_cons, List.length_append, List.length_replicate] at ih ⊢
    omega

theorem validSteps_det {target : ℕ} : ∀ (steps : List (ℕ × ℕ × ℕ × ℕ)) (ws : List ℕ),
    ValidSteps target steps ws → ∀ i j : ℕ,
      (∀ t ∈ ws, t.testBit i = t.testBit j) → target.testBit i = target.testBit j
  | [], ws, h, i, j, hz => hz target (h.mem_iff.2 (by simp))
  | (a, b, k, u) :: rest, ws, h, i, j, hz => by
    rcases h with ⟨_, _, _, hk, _, _, _, r, hr, hv⟩
    apply validSteps_det rest _ hv i j
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      have hgn : gM k a b = gN ⟨k, hk⟩ a b := rfl
      rw [hgn, gN_testBit, gN_testBit,
        hz a (hr.mem_iff.2 (by simp)), hz b (hr.mem_iff.2 (by simp))]
    · exact hz t (hr.mem_iff.2 (by simp [ht]))

theorem validSteps_zp {target : ℕ} : ∀ (steps : List (ℕ × ℕ × ℕ × ℕ)) (ws : List ℕ),
    ValidSteps target steps ws → ∀ i : ℕ,
      (∀ t ∈ ws, t.testBit i = false) → target.testBit i = false
  | [], ws, h, i, hz => hz target (h.mem_iff.2 (by simp))
  | (a, b, k, u) :: rest, ws, h, i, hz => by
    rcases h with ⟨_, _, _, hk, _, _, _, r, hr, hv⟩
    apply validSteps_zp rest _ hv i
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      have hgn : gM k a b = gN ⟨k, hk⟩ a b := rfl
      rw [hgn, gN_testBit, hz a (hr.mem_iff.2 (by simp)), hz b (hr.mem_iff.2 (by simp))]
      interval_cases k <;> rfl
    · exact hz t (hr.mem_iff.2 (by simp [ht]))

theorem validSteps_cov {nb target n0 : ℕ} (ht : target < 2 ^ nb)
    (h0 : ∀ p < n0, target.testBit p = false)
    {steps : List (ℕ × ℕ × ℕ × ℕ)} {ws : List ℕ} (h : ValidSteps target steps ws) :
    covN target (2 ^ nb - 1) n0 ws = true := by
  have hd := validSteps_det steps ws h
  have hz := validSteps_zp steps ws h
  simp only [covN, Bool.and_eq_true, List.all_eq_true, List.mem_range, covBN_iff]
  refine ⟨fun i hi => ?_, fun p hp i hi => ?_⟩
  · by_contra hc
    have h1 : ∀ t ∈ ws, t.testBit i = false := fun t htm => by
      by_contra h2; exact hc ⟨t, htm, by simpa using h2⟩
    rw [hz i h1] at hi
    exact Bool.noConfusion hi
  · by_contra hc
    have h1 : ∀ t ∈ ws, t.testBit i = t.testBit p := fun t htm => by
      by_contra h2
      refine hc ⟨t, htm, ?_⟩
      rw [sgN_bit nb target p t i ht hi]
      simpa using h2
    rw [hd i p h1, h0 p hp] at hi
    exact Bool.noConfusion hi

theorem tr_to_validSteps {target s : ℕ} {ws : List ℕ}
    (h : TR gN (strictC gN 0 fun t => t < 131072) [target] s ws) :
    ∃ steps : List (ℕ × ℕ × ℕ × ℕ), steps.length = s ∧ ValidSteps target steps ws := by
  refine TR.ind (P := fun s ws => ∃ steps, steps.length = s ∧ ValidSteps target steps ws) h
    ⟨[], rfl, List.Perm.refl _⟩ ?_ ?_
  · intro s xs zs hp _ ⟨steps, hl, hv⟩
    exact ⟨steps, hl, validSteps_perm hp hv⟩
  · intro s a b r k u hc _ ⟨steps, hl, hv⟩
    obtain ⟨ha, hb, hab, hga, hgb, hgz⟩ := hc
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨(a, b, k.val, u) :: steps, by simp [hl],
        ha, hb, hlt, k.isLt, hgz, hga, hgb, r, List.Perm.refl _, hv⟩
    · obtain ⟨k', hk', he⟩ := gM_swap k.val a b k.isLt
      have he' : gM k' b a = gN k a b := he
      refine ⟨(b, a, k', u) :: steps, by simp [hl], hb, ha, hlt, hk',
        by rw [he']; exact hgz, by rw [he']; exact hgb, by rw [he']; exact hga,
        r, List.Perm.swap b a r, by rw [he']; exact hv⟩

def lexNat : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b, k, _) :: rest => stepKey a b k * keyBound ^ rest.length + lexNat rest

theorem lexNat_lt {target : ℕ} : ∀ (steps : List (ℕ × ℕ × ℕ × ℕ)) (ws : List ℕ),
    ValidSteps target steps ws → lexNat steps < keyBound ^ steps.length
  | [], _, _ => by simp [lexNat]
  | (a, b, k, u) :: rest, ws, h => by
    rcases h with ⟨ha, hb, _, hk, _, _, _, r, _, hv⟩
    have ih := lexNat_lt rest _ hv
    have hk' := stepKey_lt ha hb hk
    simp only [lexNat, List.length_cons, pow_succ]
    have hmul : stepKey a b k * keyBound ^ rest.length + keyBound ^ rest.length ≤
        keyBound ^ rest.length * keyBound := by
      have : stepKey a b k + 1 ≤ keyBound := hk'
      calc stepKey a b k * keyBound ^ rest.length + keyBound ^ rest.length
          = (stepKey a b k + 1) * keyBound ^ rest.length := by ring
        _ ≤ keyBound * keyBound ^ rest.length := Nat.mul_le_mul_right _ this
        _ = keyBound ^ rest.length * keyBound := Nat.mul_comm _ _
    omega

theorem perm_extract_not_eq {g a : ℕ} (hne : a ≠ g) {n : ℕ} {r xs : List ℕ}
    (hp : (List.replicate n g ++ r).Perm (a :: xs)) :
    ∃ r', r.Perm (a :: r') ∧ (List.replicate n g ++ r').Perm xs := by
  have ha : a ∈ List.replicate n g ++ r := hp.mem_iff.2 (by simp)
  rcases List.mem_append.1 ha with ha | ha
  · exact absurd (List.eq_of_mem_replicate ha) hne
  · have hr' : r.Perm (a :: r.erase a) := List.perm_cons_erase ha
    refine ⟨r.erase a, hr', ?_⟩
    have h1 : (a :: (List.replicate n g ++ r.erase a)).Perm (a :: xs) :=
      ((List.perm_middle.symm).trans (List.Perm.append_left _ hr'.symm)).trans hp
    exact List.Perm.cons_inv h1

theorem validSteps_swap {target a1 b1 k1 u1 a2 b2 k2 u2 : ℕ}
    {rest : List (ℕ × ℕ × ℕ × ℕ)} {ws : List ℕ}
    (hv : ValidSteps target ((a1, b1, k1, u1) :: (a2, b2, k2, u2) :: rest) ws)
    (ha2 : a2 ≠ gM k1 a1 b1) (hb2 : b2 ≠ gM k1 a1 b1) :
    ValidSteps target ((a2, b2, k2, u2) :: (a1, b1, k1, u1) :: rest) ws := by
  rcases hv with ⟨h1a, h1b, h1lt, h1k, h1z, h1ga, h1gb, r1, hr1,
    h2a, h2b, h2lt, h2k, h2z, h2ga, h2gb, r2, hr2, hrest⟩
  obtain ⟨r1', hr1', hmid1⟩ := perm_extract_not_eq ha2 hr2
  obtain ⟨r12, hr12, hmid2⟩ := perm_extract_not_eq hb2 hmid1
  have hr1_full : r1.Perm (a2 :: b2 :: r12) := hr1'.trans (List.Perm.cons a2 hr12)
  refine ⟨h2a, h2b, h2lt, h2k, h2z, h2ga, h2gb, a1 :: b1 :: r12, ?_,
    h1a, h1b, h1lt, h1k, h1z, h1ga, h1gb, List.replicate (u2 + 1) (gM k2 a2 b2) ++ r12, ?_, ?_⟩
  · refine hr1.trans ((List.Perm.cons a1 (List.Perm.cons b1 hr1_full)).trans ?_)
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons]
    omega
  · rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_cons]
    omega
  · refine validSteps_perm ?_ hrest
    have hcomp : (List.replicate (u1 + 1) (gM k1 a1 b1) ++
        (List.replicate (u2 + 1) (gM k2 a2 b2) ++ r12)).Perm
        (List.replicate (u2 + 1) (gM k2 a2 b2) ++
          (List.replicate (u1 + 1) (gM k1 a1 b1) ++ r12)) := by
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append]
      omega
    exact (hcomp.trans (List.Perm.append_left _ hmid2)).symm

def IsCanon (prevG prevK : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (a, b, k, _) :: rest =>
    (a = prevG ∨ b = prevG ∨ prevK ≤ stepKey a b k) ∧
      IsCanon (gM k a b) (stepKey a b k) rest

theorem not_isCanon_split : ∀ (steps : List (ℕ × ℕ × ℕ × ℕ)),
    ¬ IsCanon 0 0 steps →
    ∃ l1 a1 b1 k1 u1 a2 b2 k2 u2 l2,
      steps = l1 ++ (a1, b1, k1, u1) :: (a2, b2, k2, u2) :: l2 ∧
      a2 ≠ gM k1 a1 b1 ∧ b2 ≠ gM k1 a1 b1 ∧ stepKey a2 b2 k2 < stepKey a1 b1 k1
  | [], h => absurd trivial h
  | [(_, _, _, _)], h => absurd ⟨Or.inr (Or.inr (Nat.zero_le _)), trivial⟩ h
  | (a1, b1, k1, u1) :: (a2, b2, k2, u2) :: rest, h => by
    by_cases hok : a2 = gM k1 a1 b1 ∨ b2 = gM k1 a1 b1 ∨ stepKey a1 b1 k1 ≤ stepKey a2 b2 k2
    · have hrest : ¬ IsCanon 0 0 ((a2, b2, k2, u2) :: rest) := by
        intro hc
        apply h
        exact ⟨Or.inr (Or.inr (Nat.zero_le _)), hok, hc.2⟩
      obtain ⟨l1, x1, y1, j1, v1, x2, y2, j2, v2, l2, heq, hx, hy, hlt⟩ :=
        not_isCanon_split ((a2, b2, k2, u2) :: rest) hrest
      exact ⟨(a1, b1, k1, u1) :: l1, x1, y1, j1, v1, x2, y2, j2, v2, l2,
        by simp [heq], hx, hy, hlt⟩
    · push Not at hok
      exact ⟨[], a1, b1, k1, u1, a2, b2, k2, u2, rest, rfl, hok.1, hok.2.1, hok.2.2⟩

theorem exists_canon_validSteps {target s : ℕ} {ws : List ℕ}
    (hex : ∃ steps : List (ℕ × ℕ × ℕ × ℕ), steps.length = s ∧ ValidSteps target steps ws) :
    ∃ steps : List (ℕ × ℕ × ℕ × ℕ), steps.length = s ∧ ValidSteps target steps ws ∧
      IsCanon 0 0 steps := by
  obtain ⟨steps0, hlen0, hv0⟩ := hex
  have hmain : ∀ m : ℕ, (∃ steps, steps.length = s ∧ ValidSteps target steps ws ∧ lexNat steps = m) →
      ∃ steps, steps.length = s ∧ ValidSteps target steps ws ∧ IsCanon 0 0 steps := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih ⟨steps, hlen, hv, hlex⟩
    by_cases hcan : IsCanon 0 0 steps
    · exact ⟨steps, hlen, hv, hcan⟩
    · obtain ⟨l1, a1, b1, k1, u1, a2, b2, k2, u2, l2, heq, ha2, hb2, hlt⟩ :=
        not_isCanon_split steps hcan
      have hv_swap_prefix : ∀ (p : List (ℕ × ℕ × ℕ × ℕ)) (w : List ℕ),
          ValidSteps target (p ++ (a1, b1, k1, u1) :: (a2, b2, k2, u2) :: l2) w →
          ValidSteps target (p ++ (a2, b2, k2, u2) :: (a1, b1, k1, u1) :: l2) w := by
        intro p
        induction p with
        | nil => intro w h; exact validSteps_swap h ha2 hb2
        | cons st t ih1 =>
          intro w h
          rcases st with ⟨a, b, k, u⟩
          rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, r, hr, hvt⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, r, hr, ih1 _ hvt⟩
      have hv' : ValidSteps target (l1 ++ (a2, b2, k2, u2) :: (a1, b1, k1, u1) :: l2) ws :=
        hv_swap_prefix l1 ws (heq ▸ hv)
      have hlen' : (l1 ++ (a2, b2, k2, u2) :: (a1, b1, k1, u1) :: l2).length = s := by
        rw [← hlen, heq]; simp
      have hlex_lt_prefix : ∀ p : List (ℕ × ℕ × ℕ × ℕ),
          lexNat (p ++ (a2, b2, k2, u2) :: (a1, b1, k1, u1) :: l2) <
          lexNat (p ++ (a1, b1, k1, u1) :: (a2, b2, k2, u2) :: l2) := by
        intro p
        induction p with
        | nil =>
          simp only [List.nil_append, lexNat, List.length_cons, pow_succ]
          have hpos : 0 < keyBound ^ l2.length := by
            unfold keyBound; exact pow_pos (by norm_num) _
          have hkb : 2 ≤ keyBound := by unfold keyBound; norm_num
          have hdiff : stepKey a2 b2 k2 + 1 ≤ stepKey a1 b1 k1 := hlt
          have hmul : (stepKey a2 b2 k2 + 1) * keyBound ^ l2.length ≤
              stepKey a1 b1 k1 * keyBound ^ l2.length :=
            Nat.mul_le_mul_right _ hdiff
          nlinarith
        | cons st t ih1 =>
          rcases st with ⟨a, b, k, u⟩
          simp only [List.cons_append, lexNat, List.length_append, List.length_cons]
          exact Nat.add_lt_add_left ih1 _
      have hlex_lt : lexNat (l1 ++ (a2, b2, k2, u2) :: (a1, b1, k1, u1) :: l2) < m := by
        rw [← hlex, heq]; exact hlex_lt_prefix l1
      exact ih _ hlex_lt ⟨_, hlen', hv', rfl⟩
  exact hmain (lexNat steps0) ⟨steps0, hlen0, hv0, rfl⟩

def tryG (g a b : ℕ) (f : ℕ → Bool) : Bool :=
  match g with
  | 0 => false
  | g' + 1 => g' + 1 != a && g' + 1 != b && f (g' + 1)

theorem tryG_iff (g a b : ℕ) (f : ℕ → Bool) :
    tryG g a b f = true ↔ g ≠ 0 ∧ g ≠ a ∧ g ≠ b ∧ f g = true := by
  cases g <;> simp [tryG, and_assoc]

def searchCanon (target mask n0 : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, ws, _, _ => decide (ws = [target])
  | 1, ws, prevG, prevK =>
    match ws with
    | [x, y] =>
      if x == y then false
      else
        let a := if x < y then x else y
        let b := if x < y then y else x
        let usesPrev := a == prevG || b == prevG
        [0, 1, 2, 3].any fun k =>
          (usesPrev || decide (prevK ≤ stepKey a b k)) && gM k a b == target
    | _ => false
  | s + 2, ws, prevG, prevK =>
    decide (ws.length ≤ s + 3) && covN target mask n0 ws &&
      ws.dedup.any fun a => ws.dedup.any fun b => decide (a < b) &&
        let usesPrev := a == prevG || b == prevG
        [0, 1, 2, 3].any fun k =>
          (usesPrev || decide (prevK ≤ stepKey a b k)) &&
            tryG (gM k a b) a b fun g =>
              (List.range (s + 4 - ws.length)).any fun u =>
                searchCanon target mask n0 (s + 1)
                  (List.replicate (u + 1) g ++ (ws.erase a).erase b) g (stepKey a b k)

theorem searchCanon_perm (target mask n0 : ℕ) :
    ∀ (s : ℕ) (xs zs : List ℕ) (prevG prevK : ℕ), xs.Perm zs →
      searchCanon target mask n0 s xs prevG prevK = true →
      searchCanon target mask n0 s zs prevG prevK = true
  | 0, xs, zs, _, _, hp, h => by
    simp only [searchCanon, decide_eq_true_eq] at h ⊢
    subst h
    exact List.perm_singleton.1 hp.symm
  | 1, xs, zs, prevG, prevK, hp, h => by
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · simp [searchCanon] at h
    · simp [searchCanon] at h
    · have hz : zs = [x, y] ∨ zs = [y, x] := by
        have hlen := hp.length_eq
        rcases zs with _ | ⟨u, _ | ⟨v, _ | ⟨w, r⟩⟩⟩
        · simp at hlen
        · simp at hlen
        · have hx : x ∈ [u, v] := hp.mem_iff.1 (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have hy := List.Perm.cons_inv hp
            have := List.perm_singleton.1 hy.symm
            exact Or.inl (by simp [this])
          · have hy := List.Perm.cons_inv (hp.trans (List.Perm.swap x u []))
            have h1 := List.perm_singleton.1 hy.symm
            exact Or.inr (by rw [(List.cons.inj h1).1])
        · simp at hlen
      rcases hz with rfl | rfl
      · exact h
      · simp only [searchCanon] at h ⊢
        by_cases hxy : x = y
        · subst hxy; simp at h
        · have hyx : y ≠ x := Ne.symm hxy
          have h1 : (x == y) = false := beq_false_of_ne hxy
          have h2 : (y == x) = false := beq_false_of_ne hyx
          rw [h1] at h; rw [h2]
          by_cases hlt : x < y
          · have hgt : ¬ y < x := by omega
            simpa [hlt, hgt] using h
          · have hgt : y < x := by omega
            simpa [hlt, hgt] using h
    · simp [searchCanon] at h
  | s + 2, xs, zs, prevG, prevK, hp, h => by
    simp only [searchCanon, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_dedup, tryG_iff, List.mem_range] at h ⊢
    rcases h with ⟨⟨hlen, hcov⟩, a, ha, b, hb, hab, k, hk, hord, hgz, hga, hgb, u, hu, hrec⟩
    refine ⟨⟨hp.length_eq ▸ hlen, covN_perm hp hcov⟩, a, hp.mem_iff.1 ha, b, hp.mem_iff.1 hb, hab,
      k, hk, hord, hgz, hga, hgb, u, hp.length_eq ▸ hu, ?_⟩
    exact searchCanon_perm target mask n0 (s + 1) _ _ _ _
      (List.Perm.append_left _ ((hp.erase a).erase b)) hrec

theorem canon_to_search {nb target n0 : ℕ} (ht : target < 2 ^ nb)
    (h0 : ∀ p < n0, target.testBit p = false) :
    ∀ (steps : List (ℕ × ℕ × ℕ × ℕ)) (ws : List ℕ) (prevG prevK : ℕ),
      ValidSteps target steps ws → IsCanon prevG prevK steps →
      searchCanon target (2 ^ nb - 1) n0 steps.length ws prevG prevK = true
  | [], ws, prevG, prevK, hv, _ => by
    have : ws = [target] := List.perm_singleton.1 hv
    simp [searchCanon, this]
  | [(a, b, k, u)], ws, prevG, prevK, hv, hc => by
    rcases hv with ⟨_, _, hab, hk, _, _, _, r, hr, hrest⟩
    have hrlen : r = [] := by
      have hl := hrest.length_eq
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hl
      cases r with
      | nil => rfl
      | cons _ _ => simp at hl; omega
    subst hrlen
    have hu0 : u = 0 := by
      have hl := hrest.length_eq
      simp only [List.length_append, List.length_replicate, List.length_nil,
        List.length_singleton] at hl
      omega
    subst hu0
    have hgt : gM k a b = target := by
      have : [gM k a b] = [target] := List.perm_singleton.1 hrest
      exact List.cons.inj this |>.1
    have hbase : searchCanon target (2 ^ nb - 1) n0 1 [a, b] prevG prevK = true := by
      have hne : (a == b) = false := beq_false_of_ne (by omega)
      simp only [searchCanon, hne, Bool.false_eq_true, ↓reduceIte, hab, List.any_eq_true,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨k, ?_, ?_, hgt⟩
      · interval_cases k <;> simp
      · rcases hc.1 with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
    exact searchCanon_perm target (2 ^ nb - 1) n0 1 [a, b] ws prevG prevK hr.symm hbase
  | (a, b, k, u) :: st2 :: rest, ws, prevG, prevK, hv, hc => by
    have hcov := validSteps_cov ht h0 hv
    have hlen := validSteps_len _ ws hv
    rcases hv with ⟨_, _, hab, hk, hgz, hga, hgb, r, hr, hrest⟩
    have hrlen := validSteps_len (st2 :: rest) _ hrest
    simp only [List.length_append, List.length_replicate, List.length_cons] at hrlen
    have hrec := canon_to_search ht h0 (st2 :: rest) _ (gM k a b) (stepKey a b k) hrest hc.2
    have hbase : searchCanon target (2 ^ nb - 1) n0 (rest.length + 2) (a :: b :: r) prevG prevK = true := by
      simp only [searchCanon, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_dedup, tryG_iff, List.mem_range]
      refine ⟨⟨by rw [← hr.length_eq]; simp only [List.length_cons] at hlen; omega,
        covN_perm hr hcov⟩, a, by simp, b, by simp, hab, k, ?_, ?_, hgz, hga, hgb, u, ?_, ?_⟩
      · interval_cases k <;> simp
      · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        rcases hc.1 with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · simp only [List.length_cons]; omega
      · have her : ((a :: b :: r).erase a).erase b = r := by simp
        rw [her]
        exact hrec
    exact searchCanon_perm target (2 ^ nb - 1) n0 (rest.length + 2) (a :: b :: r) ws prevG prevK
      hr.symm hbase

def bperm (rho : List ℕ) (t : ℕ) : ℕ := enc (fun i => t.testBit i) rho

theorem bperm_gN (rho : List ℕ) (k : Fin 4) (a b : ℕ) :
    bperm rho (gN k a b) = gN k (bperm rho a) (bperm rho b) := by
  unfold bperm
  rw [← enc_gate]
  congr 1
  funext i
  exact gN_testBit k a b i

theorem TRN_perm {nb target s : ℕ} (rho : List ℕ) (hlen : rho.length = nb)
    (hinv : ∀ t, t < 2 ^ nb → bperm rho (bperm rho t) = t) (h0 : bperm rho 0 = 0)
    (ht : bperm rho target = target) {ws : List ℕ}
    (h : TR gN (strictC gN 0 fun t => t < 2 ^ nb) [target] s ws) :
    TR gN (strictC gN 0 fun t => t < 2 ^ nb) [target] s (ws.map (bperm rho)) := by
  have hlt : ∀ t, bperm rho t < 2 ^ nb := fun t => by
    have := enc_lt (fun i => t.testBit i) rho
    rw [hlen] at this
    exact this
  have hinj : ∀ a b, a < 2 ^ nb → b < 2 ^ nb → bperm rho a = bperm rho b → a = b := by
    intro a b ha hb he
    rw [← hinv a ha, ← hinv b hb, he]
  have h1 := TR.map (C' := strictC gN 0 fun t => t < 2 ^ nb) (bperm rho) (bperm_gN rho) (by
    rintro k a b ⟨ha, hb, hab, hga, hgb, hgz⟩
    have hg := gN_lt_pow k a b ha hb
    refine ⟨hlt a, hlt b, fun e => hab (hinj a b ha hb e), ?_, ?_, ?_⟩
    · rw [← bperm_gN]; exact fun e => hga (hinj _ _ hg ha e)
    · rw [← bperm_gN]; exact fun e => hgb (hinj _ _ hg hb e)
    · rw [← bperm_gN, ← h0]; exact fun e => hgz (hinj _ _ hg (Nat.two_pow_pos nb) e)) h
  simp only [List.map_cons, List.map_nil, ht] at h1
  exact h1

def assignment (a : ℕ) (i : Fin 7) : Bool := a.testBit i.val

def f1Fn : BF := rst1 0 targetFn

def g5Fn : BF := rst0 6 f1Fn

def rowsG : List (Fin 7 → Bool) :=
  [assignment 3, assignment 5, assignment 9, assignment 17, assignment 21, assignment 25,
   assignment 33, assignment 37, assignment 41, assignment 49, assignment 53,
   assignment 7, assignment 11, assignment 13, assignment 19, assignment 35, assignment 57]

def rhoDE : List ℕ := [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11, 12, 13, 15, 14, 16]

theorem invDE (t : ℕ) (ht : t < 2 ^ 17) : bperm rhoDE (bperm rhoDE t) = t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 17
  · simp only [bperm, enc_testBit]
    interval_cases i <;> rfl
  · have h1 : bperm rhoDE (bperm rhoDE t) < 2 ^ 17 :=
      enc_lt (fun j => (bperm rhoDE t).testBit j) rhoDE
    have hp : 2 ^ 17 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ht hp)]

def mkG (m1 m2 m3 m4 m5 : ℕ) : List ℕ :=
  List.replicate m1 55297 ++ List.replicate m2 11410 ++ List.replicate m3 78116 ++
    List.replicate m4 83512 ++ List.replicate m5 100288

theorem mkG_perm (ws : List ℕ)
    (h : ∀ w ∈ ws, w = 55297 ∨ w = 11410 ∨ w = 78116 ∨ w = 83512 ∨ w = 100288) :
    ws.Perm (mkG (ws.count 55297) (ws.count 11410) (ws.count 78116)
      (ws.count 83512) (ws.count 100288)) := by
  rw [List.perm_iff_count]
  intro a
  simp only [mkG, List.count_append, List.count_replicate]
  by_cases h0 : a = 55297
  · subst h0; simp
  by_cases h1 : a = 11410
  · subst h1; simp
  by_cases h2 : a = 78116
  · subst h2; simp
  by_cases h3 : a = 83512
  · subst h3; simp
  by_cases h4 : a = 100288
  · subst h4; simp
  have : a ∉ ws := fun hm => by rcases h a hm with h | h | h | h | h <;> contradiction
  simp [List.count_eq_zero_of_not_mem this, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

def checkGSmall : Bool :=
  (List.range 7).all fun s =>
    (List.range (s + 2)).all fun m1 =>
      (List.range (s + 2 - m1)).all fun m2 =>
        (List.range (s + 2 - m1 - m2)).all fun m3 =>
          (List.range (s + 2 - m1 - m2 - m3)).all fun m4 =>
            (List.range (min m4 (s + 1 - m1 - m2 - m3 - m4) + 1)).all fun m5 =>
              !searchCanon 129024 131071 11 s (mkG m1 m2 m3 m4 m5) 0 0

def checkG7Slice (m1 m2 : ℕ) : Bool :=
  (List.range (9 - m1 - m2)).all fun m3 =>
    (List.range (9 - m1 - m2 - m3)).all fun m4 =>
      (List.range (min m4 (8 - m1 - m2 - m3 - m4) + 1)).all fun m5 =>
        !searchCanon 129024 131071 11 7 (mkG m1 m2 m3 m4 m5) 0 0

def checkG7Rest : Bool :=
  (List.range 9).all fun m1 =>
    (List.range (9 - m1)).all fun m2 =>
      if (m1 == 1 && (m2 == 1 || m2 == 2)) || (m1 == 2 && (m2 == 1 || m2 == 2)) then true
      else checkG7Slice m1 m2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkGSmall_true : checkGSmall = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkG7_11 : checkG7Slice 1 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkG7_12 : checkG7Slice 1 2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkG7_21 : checkG7Slice 2 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkG7_22 : checkG7Slice 2 2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkG7Rest_true : checkG7Rest = true := by decide +kernel

theorem checkG_all (s m1 m2 m3 m4 m5 : ℕ) (hs : s ≤ 7) (h54 : m5 ≤ m4)
    (hsum : m1 + m2 + m3 + m4 + m5 ≤ s + 1) :
    searchCanon 129024 131071 11 s (mkG m1 m2 m3 m4 m5) 0 0 = false := by
  by_cases hs7 : s < 7
  · have h := checkGSmall_true
    simp only [checkGSmall, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
    exact h s hs7 m1 (by omega) m2 (by omega) m3 (by omega) m4 (by omega) m5 (by omega)
  · have hse : s = 7 := by omega
    subst hse
    have hslice : checkG7Slice m1 m2 = true := by
      by_cases h11 : m1 = 1 ∧ m2 = 1
      · rw [h11.1, h11.2]; exact checkG7_11
      by_cases h12 : m1 = 1 ∧ m2 = 2
      · rw [h12.1, h12.2]; exact checkG7_12
      by_cases h21 : m1 = 2 ∧ m2 = 1
      · rw [h21.1, h21.2]; exact checkG7_21
      by_cases h22 : m1 = 2 ∧ m2 = 2
      · rw [h22.1, h22.2]; exact checkG7_22
      have hr := checkG7Rest_true
      simp only [checkG7Rest, List.all_eq_true, List.mem_range] at hr
      have h1 := hr m1 (by omega) m2 (by omega)
      have hcond : ((m1 == 1 && (m2 == 1 || m2 == 2)) || (m1 == 2 && (m2 == 1 || m2 == 2))) = false := by
        cases h : ((m1 == 1 && (m2 == 1 || m2 == 2)) || (m1 == 2 && (m2 == 1 || m2 == 2)))
        · rfl
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
          · exact absurd ⟨rfl, rfl⟩ h11
          · exact absurd ⟨rfl, rfl⟩ h12
          · exact absurd ⟨rfl, rfl⟩ h21
          · exact absurd ⟨rfl, rfl⟩ h22
      rw [ite_eq_right_iff.2 (fun ht => by rw [hcond] at ht; exact Bool.noConfusion ht)] at h1
      exact h1
    simp only [checkG7Slice, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hslice
    exact hslice m3 (by omega) m4 (by omega) m5 (by omega)

theorem g5Fn_lower : ¬ UC gF 7 (sourceVars ({1, 2, 3, 4, 5} : Finset (Fin 7))) g5Fn := by
  intro hu
  have hg : enc g5Fn rowsG = 129024 := by decide
  have hv : ∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 7)),
      enc (var i) rowsG = 55297 ∨ enc (var i) rowsG = 11410 ∨
      enc (var i) rowsG = 78116 ∨ enc (var i) rowsG = 83512 ∨
      enc (var i) rowsG = 100288 := by decide
  have hu2 : UC gN 7
      (fun w => w = 55297 ∨ w = 11410 ∨ w = 78116 ∨ w = 83512 ∨ w = 100288)
      (enc g5Fn rowsG) :=
    UC_map (fun w => enc w rowsG) (fun k a b => enc_gate k a b rowsG) 7 _ _ g5Fn
      (by rintro w ⟨i, hi, rfl⟩; exact hv i hi) hu
  rw [hg] at hu2
  obtain ⟨t', ht, ws, hws, hr⟩ := normalize gN 0 (fun t => t < 2 ^ 17) (gN_lt_pow (m := 17))
    gN_zero_left gN_zero_right gN_self 7 _ 129024
    (by rintro w (rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide) hu2
  have hp := mkG_perm ws fun w hw => (hws w hw).1
  have hl := TR.len hr
  rw [hp.length_eq] at hl
  simp only [mkG, List.length_append, List.length_replicate, List.length_singleton] at hl
  have hsorted : ∃ m4 m5, m5 ≤ m4 ∧ m4 + m5 = ws.count 83512 + ws.count 100288 ∧
      ∃ ws' : List ℕ, ws'.Perm (mkG (ws.count 55297) (ws.count 11410) (ws.count 78116) m4 m5) ∧
        TR gN (strictC gN 0 fun t => t < 2 ^ 17) [129024] t' ws' := by
    by_cases h54 : ws.count 100288 ≤ ws.count 83512
    · exact ⟨ws.count 83512, ws.count 100288, h54, rfl, ws, hp, hr⟩
    · refine ⟨ws.count 100288, ws.count 83512, by omega, by omega,
        ws.map (bperm rhoDE), (hp.map _).trans ?_,
        TRN_perm rhoDE rfl invDE (by decide) (by decide) hr⟩
      have e1 : bperm rhoDE 55297 = 55297 := by decide
      have e2 : bperm rhoDE 11410 = 11410 := by decide
      have e3 : bperm rhoDE 78116 = 78116 := by decide
      have e4 : bperm rhoDE 83512 = 100288 := by decide
      have e5 : bperm rhoDE 100288 = 83512 := by decide
      simp only [mkG, List.map_append, List.map_replicate, e1, e2, e3, e4, e5]
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append, List.count_replicate]
      omega
  obtain ⟨m4, m5, h54, hsum45, ws', hp', hr'⟩ := hsorted
  have hr17 : TR gN (strictC gN 0 fun t => t < 131072) [129024] t' ws' :=
    TR.monoC (fun _ _ _ ⟨ha, hb, hrest⟩ => ⟨by norm_num at ha ⊢; exact ha,
      by norm_num at hb ⊢; exact hb, hrest⟩) hr'
  obtain ⟨steps, hlen, hvst, hcan⟩ := exists_canon_validSteps (tr_to_validSteps hr17)
  have hsc := canon_to_search (nb := 17) (n0 := 11) (by norm_num)
    (by intro p hp; interval_cases p <;> rfl) steps ws' 0 0 hvst hcan
  rw [hlen] at hsc
  have hsc' := searchCanon_perm 129024 131071 11 t' ws'
    (mkG (ws.count 55297) (ws.count 11410) (ws.count 78116) m4 m5) 0 0 hp' hsc
  have hfalse := checkG_all t' (ws.count 55297) (ws.count 11410) (ws.count 78116) m4 m5
    ht h54 (by omega)
  rw [hsc'] at hfalse
  exact Bool.noConfusion hfalse

theorem lower_with_not (C : Circuit) (hfan : FanInTwo C)
    (hnot : ∃ g ∈ C.gates, g.op = GateOp.not)
    (heval : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = targetFn x) :
    11 ≤ C.size := by
  have hg : (wiresF C.gates (List.ofFn var)).getD C.output zF = targetFn := by
    funext x
    rw [← heval x, ← getD_map_x, ← wires_eq]
    simp only [Circuit.eval, Circuit.wires, List.map_ofFn]
    rfl
  have hstart := trans_binary C.gates (List.ofFn var) (sourceVars Finset.univ) hfan (by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    exact Or.inr ⟨i, Finset.mem_univ i, ori_zp rfl⟩) C.output
  rw [hg, ori_zp (by decide : targetFn (fun _ => false) = false)] at hstart
  rcases hstart with e | huc0
  · have c := congrFun e (assignment 7)
    exact False.elim ((by decide : targetFn (assignment 7) ≠ false) c)
  obtain ⟨t1, ht1, huc1⟩ := remove_var1 targetFn 0 Finset.univ (countBinary C.gates)
    ⟨assignment 10, by decide⟩
    (by
      intro h
      have c := congrFun h (assignment 7)
      exact (by decide : f1Fn (assignment 7) ≠ false) c) huc0
  change UC gF t1 (sourceVars (Finset.univ.erase 0)) f1Fn at huc1
  obtain ⟨t2, ht2, huc2⟩ := remove_var0 f1Fn 6 (Finset.univ.erase 0) t1
    ⟨assignment 66, by decide⟩
    (by
      intro h
      have c := congrFun h (assignment 7)
      exact (by decide : g5Fn (assignment 7) ≠ false) c) huc1
  change UC gF t2 (sourceVars ((Finset.univ.erase 0).erase 6)) g5Fn at huc2
  have hsub : ((Finset.univ.erase 0).erase 6 : Finset (Fin 7)) = {1, 2, 3, 4, 5} := by decide
  rw [hsub] at huc2
  have hlt := countBinary_lt C.gates hnot
  by_contra! hsmall
  have ht2le : t2 ≤ 7 := by
    change C.gates.length < 11 at hsmall
    omega
  exact g5Fn_lower (UC_le ht2le huc2)

theorem main_proof (s : ℕ) (h : HasCircuitSize 7 targetFn s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = targetFn x := by
  obtain ⟨C, hfan, hsize, heval⟩ := h
  by_cases hnot : ∃ g ∈ C.gates, g.op = GateOp.not
  · have hge := lower_with_not C hfan hnot heval
    exact ⟨witness, witness_mono, by rw [witness_size]; omega, witness_eval⟩
  · refine ⟨C, ?_, hsize, heval⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact False.elim (hnot ⟨g, hg, h1⟩)

end PEqualNP.Outside.L_meta_115274

theorem PEqualNP.Outside.L_meta_115274 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082531822081236563368676071037266112 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822081236563368676071037266112 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) := by
  have hnum : PEqualNP.Outside.L_meta_115274.targetNum = 312082531822081236563368676071037266112 := by
    decide
  have hfun : (fun x : Fin 7 → Bool => Nat.testBit 312082531822081236563368676071037266112
      (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = PEqualNP.Outside.L_meta_115274.targetFn := by
    funext x
    simp only [PEqualNP.Outside.L_meta_115274.targetFn, hnum]
  intro s h
  rw [hfun] at h
  obtain ⟨C, hm, hs, he⟩ := PEqualNP.Outside.L_meta_115274.main_proof s h
  exact ⟨C, hm, hs, fun x => (he x).trans (congrFun hfun.symm x)⟩


