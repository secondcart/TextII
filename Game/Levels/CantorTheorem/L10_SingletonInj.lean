import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 10
Title "一点集合に送る写像は単射"

Introduction "
二つの一点集合 `{a}` と `{b}` が一致するとします。第9問で得た所属を使って、`a` と `b` をどう比べられますか。
"

/-- 一点集合に送る写像は単射。 -/
Statement {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  Hint "単射性の定義に沿って、二つの入力と一点集合どうしの等式を受け取ります。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "第9問を使い、最初の入力 {a} がその行き先に属することを記録します。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {a} ∈ TextII.cantorSingleton {a} := TextII.cantorSingletonMem {a}`"
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  Hint "等式 {h} で {ha} を書き換え、もう一方の一点集合への所属を得ます。"
  Hint (hidden := true) "入力例　`rw [{h}] at {ha}`"
  rw [h] at ha
  Hint "一点集合への所属から、二つの入力の等号を取り出しましょう。"
  Hint (hidden := true) "入力例　`exact Set.mem_singleton_iff.mp {ha}`"
  exact Set.mem_singleton_iff.mp ha

NewTheorem TextII.cantorSingletonMem

Conclusion "
### 証明を振り返る
`a ∈ {a}` と `{a} = {b}` から `a ∈ {b}` が従います。後者は `a = b` と同値です。したがって一点集合に送る写像は単射です。
"
