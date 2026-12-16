import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 10
Title "一元集合への写像は単射"

Introduction "
a を一点集合 {a} に送れば元を失わずに冪集合へ移せます。全射を否定する対角線論法と組み合わせて濃度を比べましょう。

途中で `a ∈ TextII.cantorSingleton a` が分かると、どの条件に使えるでしょうか。
"

/-- 一元集合への写像は単射。 -/
Statement {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  Hint (strict := true) "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "元 {a} は自身の一元集合に属します。途中で使う `{a} ∈ TextII.cantorSingleton {a}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {a} ∈ TextII.cantorSingleton {a} := TextII.cantorSingletonMem {a}`"
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  Hint (strict := true) "一元集合の等号を所属条件に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {ha}`"
  rw [h] at ha
  Hint (strict := true) "一元集合の所属条件から入力の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_singleton_iff.mp {ha}`"
  exact Set.mem_singleton_iff.mp ha

NewTheorem TextII.cantorSingletonMem

Conclusion "
### 証明を振り返る
{x} = {y} なら、x は {y} にも属するので x = y です。元を一点集合に包んでも区別は失われません。
"
