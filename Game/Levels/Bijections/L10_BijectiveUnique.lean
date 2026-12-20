import Game.Topics.Bijections

World "Bijections"
Level 10
Title "全単射と入力の一意存在"

Introduction "
第4回で学んだ量化の順序に注意し、第9問の観察を一般の写像で確かめます。`∀ y, ∃! x, f x = y` の `∃!` は「ただ一つ存在する」です。全単射のどちらの条件が存在を、どちらが一意性を保証するでしょうか。
"

/-- 全単射と入力の一意存在。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∀ y : β, ∃! x : α, f x = y := by
  Hint "同値を二方向に分けます。最初は `Function.Bijective {f} → ∀ (y : {β}), ∃! x, {f} x = y` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "全単射性を仮定し、任意の出力 y を取ります。"
  Hint (hidden := true) "入力例　`intro hf y`"
  intro hf y
  Hint "単射性 hi と全射性 hs を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hf} with ⟨hi, hs⟩`"
  rcases hf with ⟨hi, hs⟩
  Hint (strict := true) "全射性から出力 {y} を与える入力 x を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hs} {y} with ⟨x, hx⟩`"
  rcases hs y with ⟨x, hx⟩
  Hint "{x} とその出力の等号を与え、一意性を残します。"
  Hint (hidden := true) "入力例　`refine ⟨{x}, {hx}, ?_⟩`"
  refine ⟨x, hx, ?_⟩
  Hint "別の候補 z と {f} z = {y} を取ります。"
  Hint (hidden := true) "入力例　`intro z hz`"
  intro z hz
  Hint (strict := true) "二つの値が同じ {y} に等しいので、出力同士の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {f} {z} = {f} {x} := {hz}.trans {hx}.symm`"
  have heq : f z = f x := hz.trans hx.symm
  Hint "単射性を使って {z} = {x} を得ます。"
  Hint (hidden := true) "入力例　`exact {hi} {heq}`"
  exact hi heq
  Hint "逆方向：すべての出力に入力が一意に存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "単射性と全射性を別々に証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "出力 {f} {a} に対応する唯一の入力を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} ({f} {a}) with ⟨x, hx, huniq⟩`"
  rcases h (f a) with ⟨x, hx, huniq⟩
  Hint (strict := true) "{a} も出力 {f} {a} を与えるので、その唯一の入力に等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {a} = {x} := {huniq} {a} rfl`"
  have ha : a = x := huniq a rfl
  Hint (strict := true) "{b} も同じ出力を与えるので、同じ唯一の入力に等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {b} = {x} := {huniq} {b} {hab}.symm`"
  have hb : b = x := huniq b hab.symm
  Hint "{a} と {b} がともに {x} に等しいことを使います。"
  Hint (hidden := true) "入力例　`exact {ha}.trans {hb}.symm`"
  exact ha.trans hb.symm
  Hint "全射性：任意の出力 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "一意存在の証明を分解します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} {y} with ⟨x, hx, huniq⟩`"
  rcases h y with ⟨x, hx, huniq⟩
  Hint "一意性は不要で、入力とその出力の等号を与えます。"
  Hint (hidden := true) "入力例　`exact ⟨{x}, {hx}⟩`"
  exact ⟨x, hx⟩

Conclusion "
### 証明を振り返る
出力ごとの原像の存在が全射性、存在する原像が一つに限られることが単射性を与えます。合わせた条件が一意存在です。

### 紙で考える課題

`{1, 2, 3}` から `{a, b}` への写像で、全射の例と、単射でも全射でもない例を一つずつ作りましょう。単射も作れるでしょうか。各出力に対応する入力の個数で説明してください。向きを逆にするとどうでしょうか。
"
