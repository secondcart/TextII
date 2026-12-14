# 第18ワールド：濃度と全単射
Math215 第II巻第18章（第31回講座、本文205〜212ページ、演習18.5）。
定理18.3は集合族の構成から証明します。`Cardinal` は導入しません。ZF の証明と異なり、この Lean 実装は `Classical.choose` を使用します。
ゲームでは平坦なタクティク列を使い、自然数の帰納法は基底と帰納段階を `Nat.rec` で組み合わせます。

## 1. 濃度の一致の定義
集合そのものの等号と濃度の一致は異なります。SameSize は全単射の存在を表す命題です。
```lean
example {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  rfl
```
ここで証明した内容を次の問題でも利用します。

## 2. 全単射の存在と全単射性
Equiv は写像と逆写像を持つ構造です。Nonempty はそのような構造が存在することを主張します。
```lean
example {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact ⟨e, e.bijective⟩
  intro h
  rcases h with ⟨f, hf⟩
  exact ⟨Equiv.ofBijective f hf⟩
```
ここで証明した内容を次の問題でも利用します。

## 3. 命題18.2：反射性
恒等写像は全単射です。Equiv.refl は恒等写像を全単射としてまとめたものです。
```lean
example (α : Type*) : TextII.SameSize α α := by
  exact ⟨Equiv.refl α⟩
```
ここで証明した内容を次の問題でも利用します。

## 4. 命題18.2：対称性
全単射の逆写像も全単射です。
```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩
```
ここで証明した内容を次の問題でも利用します。

## 5. 命題18.2：推移性
二つの全単射を合成すると全単射です。e.trans d は d を e の後に適用します。
```lean
example {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  rcases hab with ⟨e⟩
  rcases hbc with ⟨d⟩
  exact ⟨e.trans d⟩
```
ここで証明した内容を次の問題でも利用します。

## 6. 有限型：要素数の一致から濃度の一致
同じ個数の番号への全単射を使います。番号の個数を等号で書き換えてから、β への逆向きの全単射を作ります。
```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  rw [h]
  exact (Fintype.equivFin β).symm
```
ここで証明した内容を次の問題でも利用します。

## 7. 有限型：濃度と要素数の一致
前回の要素数の一意性と今回の濃度の一致を結び付けます。
```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact Fintype.card_congr e
  intro h
  exact TextII.cardEqToSize h
```
ここで証明した内容を次の問題でも利用します。

## 8. 単射を構造としてまとめる
α ↪ β は写像と単射性の証明を持つ型です。全射性は要求されません。
```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  exact ⟨TextII.embeddingOfInj f hf⟩
```
ここで証明した内容を次の問題でも利用します。

## 9. 後続写像は単射を与える
前回の後続写像の単射性を再利用します。後続写像は0に到達しないため全射ではありません。
```lean
example : TextII.SizeLE ℕ ℕ := by
  exact TextII.sizeLEOfInj Nat.succ TextII.succInjective
```
ここで証明した内容を次の問題でも利用します。

## 10. 定理18.3：出発点の定義
g の像に属さない元を A₀ とします。g を逆向きに利用できない元です。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  rfl
```
ここで証明した内容を次の問題でも利用します。

## 11. 定理18.3：次の段階の定義
Aₙ₊₁ は Aₙ に f を適用してから g を適用した像です。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  rfl
```
ここで証明した内容を次の問題でも利用します。

## 12. 定理18.3：すべての段階の和集合
A* の元は少なくとも一つの段階に所属します。第8回の集合族を復習します。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  change a ∈ (⋃ n : ℕ, TextII.sbStage f g n) ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n
  exact Set.mem_iUnion
```
ここで証明した内容を次の問題でも利用します。

## 13. A* は合成写像について閉じている
所属する段階 n を取り出し、次の段階 n+1 に移ることを証明します。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  apply (TextII.sbStarMem f g (g (f a))).mpr
  refine ⟨n + 1, ?_⟩
  change g (f a) ∈ (g ∘ f) '' TextII.sbStage f g n
  exact ⟨a, hn, rfl⟩
```
ここで証明した内容を次の問題でも利用します。

## 14. A* の外では g の原像が存在する
A₀ は A* の一部です。g の像に属さないと仮定すると A₀ に属するので矛盾します。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  classical
  by_contra hr
  apply ha
  apply (TextII.sbStarMem f g a).mpr
  refine ⟨0, ?_⟩
  exact hr
```
ここで証明した内容を次の問題でも利用します。

## 15. 条件分岐：A* の中での値
if ha : P then ... else ... は分岐内で条件の証明を利用できます。真の場合には dif_pos を使います。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  classical
  unfold TextII.sbMap
  rw [dif_pos ha]
```
ここで証明した内容を次の問題でも利用します。

## 16. 条件分岐：A* の外での値
偽の場合は g の原像を選びます。Classical.choose_spec により原像が条件を満たすことを得ます。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  classical
  unfold TextII.sbMap
  rw [dif_neg ha]
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)
```
ここで証明した内容を次の問題でも利用します。

## 17. 単射性の準備：両方とも中側
両方が A* の中にある場合、f の単射性で入力を区別できます。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  exact hf heq
```
ここで証明した内容を次の問題でも利用します。

## 18. 単射性の準備：両方とも外側
両方が A* の外なら、両辺に g を適用すると元の入力に戻ります。ここでは g の単射性は不要です。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  have h := congrArg g heq
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  exact h
```
ここで証明した内容を次の問題でも利用します。

## 19. 単射性の核心：中側と外側の衝突はない
A* が合成写像について閉じているからこそ、異なる分岐の出力が一致することはありません。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  intro heq
  rw [TextII.sbInside f g a ha] at heq
  have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)
  have hm := TextII.sbStarClosed f g a ha
  rw [hab] at hm
  exact hb hm
```
ここで証明した内容を次の問題でも利用します。

## 20. 定理18.3：構成した写像は単射
二つの入力が A* に属するかで四通りに分けます。既に証明した三つの補助定理を組み合わせます。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  classical
  intro a b hab
  by_cases ha : a ∈ TextII.sbStar f g
  by_cases hb : b ∈ TextII.sbStar f g
  exact TextII.sbBothInside f g hf a b ha hb hab
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  by_cases hb : b ∈ TextII.sbStar f g
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  exact TextII.sbBothOutside f g a b ha hb hab
```
ここで証明した内容を次の問題でも利用します。

## 21. 全射性の準備：後続段階から一つ戻る
g(b) が後続段階に属するとき、g の単射性から f(a)=b となる元を取り出せます。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  change g b ∈ (g ∘ f) '' TextII.sbStage f g n at hn
  rcases hn with ⟨a, ha, heq⟩
  refine ⟨a, ?_, ?_⟩
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  apply hg
  exact heq
```
ここで証明した内容を次の問題でも利用します。

## 22. 全射性の準備：g(b) が中側なら一つ戻れる
g(b) は g の像なので A₀ には属せません。段階が0か後続かで場合分けし、前問の定理を使います。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  cases n
  change g b ∉ Set.range g at hn
  exact False.elim (hn ⟨b, rfl⟩)
  exact TextII.sbStepBackSucc f g hg b _ hn
```
ここで証明した内容を次の問題でも利用します。

## 23. 全射性の準備：g(b) が中側の場合
一つ前の段階から得られる a を証人とします。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  refine ⟨a, ?_⟩
  rw [TextII.sbInside f g a ha]
  exact heq
```
ここで証明した内容を次の問題でも利用します。

## 24. 全射性の準備：g(b) が外側の場合
外側では a=g(b) が原像です。g の単射性で目的の等号を得ます。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  refine ⟨g b, ?_⟩
  apply hg
  exact TextII.sbOutside f g (g b) hb
```
ここで証明した内容を次の問題でも利用します。

## 25. 定理18.3：構成した写像は全射
g(b) が A* に属するかどうかで、二種類の証人を使い分けます。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  classical
  intro b
  by_cases hb : g b ∈ TextII.sbStar f g
  exact TextII.sbSurjInside f g hg b hb
  exact TextII.sbSurjOutside f g hg b hb
```
ここで証明した内容を次の問題でも利用します。

## 26. 定理18.3：Schröder–Bernsteinの定理
構成した写像の単射性と全射性を組み合わせます。既存の Schröder–Bernstein の定理を使わず、集合族から証明しました。
```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  exact TextII.sbInjective f g hf
  exact TextII.sbSurjective f g hg
```
ここで証明した内容を次の問題でも利用します。

## 27. 自然数の例：A₀ は0だけ
Lean の自然数は0始まりです。教科書の正の自然数の例を1だけずらしています。
```lean
example : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  apply Set.ext
  intro a
  change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0
  constructor
  intro h
  by_contra hn
  apply h
  exact ⟨a - 1, by omega⟩
  intro h ha
  rcases ha with ⟨b, hb⟩
  omega
```
ここで証明した内容を次の問題でも利用します。

## 28. 自然数の例：Aₙ₊₁ の形
Aₙ が2nだけからなると仮定し、二回後続写像を適用した集合を求めます。
```lean
example (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  apply Set.ext
  intro a
  change (∃ x ∈ TextII.sbStage Nat.succ Nat.succ n, Nat.succ (Nat.succ x) = a) ↔ a = 2 * (n + 1)
  rw [ih]
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx
  omega
  intro ha
  refine ⟨2 * n, ?_, ?_⟩
  exact Set.mem_singleton_iff.mpr rfl
  omega
```
ここで証明した内容を次の問題でも利用します。

## 29. 自然数の例：集合族を帰納法で求める
基底と帰納段階を Nat.rec に渡します。各段階が偶数2nだけからなることを証明します。
```lean
example (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  exact Nat.rec (motive := fun k => TextII.sbStage Nat.succ Nat.succ k = ({2 * k} : Set ℕ)) TextII.succStageZero TextII.succStageStep n
```
ここで証明した内容を次の問題でも利用します。

## 30. 自然数の例：A* の元は偶数
各段階が2nの一点集合であるため、その和集合は偶数全体です。
```lean
example (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  constructor
  intro ha
  rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩
  rw [TextII.succStageExample n] at hn
  exact ⟨n, Set.mem_singleton_iff.mp hn⟩
  intro h
  rcases h with ⟨n, hn⟩
  apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr
  refine ⟨n, ?_⟩
  rw [TextII.succStageExample n]
  exact Set.mem_singleton_iff.mpr hn
```
ここで証明した内容を次の問題でも利用します。

## 31. 自然数の例：奇数は A* の外側
0始まりでは奇数は A* に属しません。
```lean
example (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  intro h
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  omega
```
外側の計算規則を適用する準備ができました。

## 32. 自然数の例：隣り合う二数を交換する
教科書では1と2、3と4を交換します。0始まりの Lean では2nと2n+1が交換されます。
```lean
example (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  have ho := TextII.succOddOutside n
  constructor
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  omega
```
ここで証明した内容を次の問題でも利用します。

## 33. 半開区間から閉区間への単射
半開区間の元は閉区間にも属します。包含写像の等号は値の等号を与えます。
```lean
example : Function.Injective TextII.halfToClosed := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : TextII.ClosedInterval => x.val) hab
```
ここで証明した内容を次の問題でも利用します。

## 34. 縮小写像の値が半開区間に属する
閉区間の元を2で割ると0以上1未満になります。
```lean
example (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  constructor
  linarith [x.property.1]
  linarith [x.property.2]
```
ここで証明した内容を次の問題でも利用します。

## 35. 閉区間から半開区間への単射
2で割った値が等しければ元の値が等しいことを利用します。
```lean
example : Function.Injective TextII.closedToHalf := by
  intro a b hab
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  apply Subtype.ext
  change a.val = b.val
  linarith
```
ここで証明した内容を次の問題でも利用します。

## 36. 半開区間と閉区間の濃度は等しい
二方向の単射を構成したので定理18.3を適用できます。真部分集合でも濃度が等しいことがあります。
```lean
example : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  rcases TextII.schroederBernstein TextII.halfToClosed TextII.closedToHalf TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩
```
ここで証明した内容を次の問題でも利用します。

## 37. 濃度の比較：反射性
恒等写像の単射性を利用します。
```lean
example (α : Type*) : TextII.SizeLE α α := by
  apply TextII.sizeLEOfInj (id : α → α)
  intro a b h
  exact h
```
ここで証明した内容を次の問題でも利用します。

## 38. 濃度の比較：推移性
二つの単射を合成することで、濃度の大小の推移性を示します。
```lean
example {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  rcases hab with ⟨f⟩
  rcases hbc with ⟨g⟩
  apply TextII.sizeLEOfInj (g ∘ f)
  exact TextII.compInjective f g f.injective g.injective
```
ここで証明した内容を次の問題でも利用します。

## 39. 濃度の比較：反対称性に対応する性質
二方向の単射から得られるのは集合の等号ではなく、濃度の一致です。
```lean
example {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  rcases hab with ⟨f⟩
  rcases hba with ⟨g⟩
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩
```
ここで証明した内容を次の問題でも利用します。

## 40. 濃度の一致なら二方向の単射が存在する
全単射自身と逆写像はいずれも単射です。
```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  rcases h with ⟨e⟩
  constructor
  exact TextII.sizeLEOfInj e e.injective
  exact TextII.sizeLEOfInj e.symm e.symm.injective
```
ここで証明した内容を次の問題でも利用します。

## 41. 濃度の一致と二方向の大小
Schröder–Bernsteinの定理と逆方向を組み合わせます。
```lean
example {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  constructor
  exact TextII.sameSizeToLE
  intro h
  exact TextII.sizeLEAntisymm h.1 h.2
```
ここで証明した内容を次の問題でも利用します。

## 42. 有限型の大小：番号の包含写像
m≤n なら Fin m の元は同じ番号で Fin n に送れます。
```lean
example {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  intro a b hab
  apply Fin.ext
  exact congrArg (fun x : Fin n => x.val) hab
```
ここで証明した内容を次の問題でも利用します。

## 43. 有限型：要素数の大小から濃度の大小
α の番号付け、番号の包含写像、β の番号付けの逆を合成します。
```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))
  intro a b hab
  apply (Fintype.equivFin α).injective
  apply TextII.finIncludeInj h
  apply (Fintype.equivFin β).symm.injective
  exact hab
```
ここで証明した内容を次の問題でも利用します。

## 44. 有限型：濃度の大小と要素数の大小
有限型では濃度の大小は要素数の大小と一致します。
```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨f⟩
  exact Fintype.card_le_of_injective f f.injective
  intro h
  exact TextII.cardLEToSize h
```
ここで証明した内容を次の問題でも利用します。

## 45. 有限型：濃度の狭義不等式
濃度が真に小さいとは以下であり、同じ濃度ではないことです。
```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  unfold TextII.SizeLT
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  omega
```
ここで証明した内容を次の問題でも利用します。

## 46. 演習18.5-A：正の自然数から整数への単射
第4回で導入した PosNat を再利用します。自然数を整数へ変換しても異なる値は同一視されません。
```lean
example : Function.Injective TextII.posToInt := by
  intro a b hab
  apply Subtype.ext
  change (a.val : ℤ) = (b.val : ℤ) at hab
  omega
```
ここで証明した内容を次の問題でも利用します。

## 47. 演習18.5-B：符号化の値は正
非負整数は2z+1、負整数は-2zに送ります。どちらも正の整数になります。
```lean
example (z : ℤ) : 0 < TextII.intCode z := by
  by_cases hz : 0 ≤ z
  unfold TextII.intCode
  rw [if_pos hz]
  omega
  unfold TextII.intCode
  rw [if_neg hz]
  omega
```
ここで証明した内容を次の問題でも利用します。

## 48. 演習18.5-B：整数の符号化は単射
同符号なら線形等式から入力の一致を導き、異符号なら奇数と偶数の一致から矛盾を導きます。
```lean
example : Function.Injective TextII.intCode := by
  intro a b hab
  by_cases ha : 0 ≤ a
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, if_pos ha, if_pos hb] at hab
  omega
  simp only [TextII.intCode, if_pos ha, if_neg hb] at hab
  omega
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, if_neg ha, if_pos hb] at hab
  omega
  simp only [TextII.intCode, if_neg ha, if_neg hb] at hab
  omega
```
ここで証明した内容を次の問題でも利用します。

## 49. 演習18.5-B：型変換で値は失われない
Int.toNat は負の整数に適用すると0になります。今回は符号化した値が正なので元に戻せます。
```lean
example (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))
```
ここで証明した内容を次の問題でも利用します。

## 50. 演習18.5-B：自然数に変換しても正
正の整数を自然数に変換しても値が正であることを示し、PosNat を構成する準備をします。
```lean
example (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  have hp := TextII.intCodePos z
  have hc := TextII.intCodeCast z
  omega
```
ここで証明した内容を次の問題でも利用します。

## 51. 演習18.5-B：正の自然数の値を整数で読む
PosNat と整数の間の型変換を補助定理としてまとめます。
```lean
example (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  change ((TextII.intCode z).toNat : ℤ) = TextII.intCode z
  exact TextII.intCodeCast z
```
ここで証明した内容を次の問題でも利用します。

## 52. 演習18.5-B：整数から正の自然数への単射
符号化自体の単射性と、自然数への変換によって情報が失われないことを組み合わせます。
```lean
example : Function.Injective TextII.intToPos := by
  intro a b hab
  have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab
  change ((TextII.intToPos a).val : ℤ) = ((TextII.intToPos b).val : ℤ) at h
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  exact TextII.intCodeInj h
```
ここで証明した内容を次の問題でも利用します。

## 53. 演習18.5：自然数と整数の濃度は等しい
二方向の単射から濃度の一致を導きます。教科書の指定通り Schröder–Bernstein の定理を利用します。
```lean
example : TextII.SameSize TextII.PosNat ℤ := by
  apply TextII.sizeLEAntisymm
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj
```
演習18.5を完了しました。次回は可算集合を学びます。

## 参考：Mathlib の定理を利用する別解

この別解はゲームの模範解答には使用しません。通常の Lean ファイルで利用する際には、必要に応じて次のモジュールを import してください（ゲーム本体の依存関係は増やしていません）。

```lean
import Mathlib.SetTheory.Cardinal.SchroederBernstein

example {α β : Type*} (f : α → β) (g : β → α)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : α → β, Function.Bijective h := by
  exact Function.Embedding.schroeder_bernstein hf hg
```

定義と定理の収録先は Mathlib v4.36.0 の公開ソース（https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean）で確認しました。
