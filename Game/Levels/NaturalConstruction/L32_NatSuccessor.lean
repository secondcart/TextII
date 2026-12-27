import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 32
Title "自然数のモデルで後者の所属条件を確かめる"

Introduction "
第31問の読み方で、`Nat.succ x` の元はどう表されるでしょうか。`x` より小さい自然数に、ちょうど `x` が加わることを確かめます。
"

/-- 自然数のモデルで後者の所属条件を確かめる。 -/
Statement : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  Hint "後者を取る数と、所属を調べる数の順に受け取ります。"
  Hint (hidden := true) "入力例　`intro x y`"
  intro x y
  Hint "両辺の `TextII.natMem` を不等号に直します。"
  Hint (hidden := true) "入力例　`change {y} < Nat.succ {x} ↔ {y} < {x} ∨ {y} = {x}`"
  change y < Nat.succ x ↔ y < x ∨ y = x
  Hint "連続する自然数の間に自然数がないことを `omega` で使います。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.natSuccessor
DisabledTheorem TextII.natSuccessor

Conclusion "
### 証明を振り返る
自然数では `y < x + 1` と `y ≤ x` が同値です。後者は `y < x ∨ y = x` と書けるので、`Nat.succ` は第1問の後者の所属条件を満たします。
"
