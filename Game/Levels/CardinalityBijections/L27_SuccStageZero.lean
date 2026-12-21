import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 27
Title "後続写像の例：最初の段階"

Introduction "
第26問で作った写像を自然数で追ってみましょう。f と g を両方とも後続写像 `Nat.succ` にします。第17回第45問で見つけた、出力に現れない数が出発点です。ほかにも出発点はあるでしょうか。
"

/-- 後続写像の例：最初の段階。 -/
Statement : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  Hint "外延性で、任意の自然数が両辺に属する条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext a`"
  ext a
  Hint "後続写像の像に入らない条件と、一点集合に属する条件をそれぞれ読み直します。"
  Hint (hidden := true) "入力例　`change (¬ ∃ b : ℕ, Nat.succ b = {a}) ↔ {a} = 0`"
  change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0
  Hint "同値を二方向に分けます。最初は `(¬∃ b, b.succ = {a}) → {a} = 0` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{a} に前の自然数がないと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{a} が0でないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint "前の自然数が存在することを示せば矛盾します。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "{a} が 0 でなければ、どの自然数の後続が {a} になるでしょうか。"
  Hint (hidden := true) "入力例　`exact ⟨{a} - 1, by omega⟩`"
  exact ⟨a - 1, by omega⟩
  Hint "{a}=0 と原像の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h ha`"
  intro h ha
  Hint "後続が {a} となる b を取り出します。"
  Hint (hidden := true) "入力例　`rcases {ha} with ⟨b, hb⟩`"
  rcases ha with ⟨b, hb⟩
  Hint "後続が0になることはないので矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.schroederBernstein

Conclusion "
### 証明を振り返る
自然数の 0 は後続写像の像に入りません。正の自然数 a には直前の数があるので、ほかに漏れる数はありません。よって `A₀ = {0}` です。ここでの背理法では、自然数の 0 との等号を判定できます。
"
