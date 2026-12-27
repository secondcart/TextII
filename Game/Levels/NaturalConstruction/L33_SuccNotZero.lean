import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 33
Title "Peano の性質を示す　後者は 0 にならない"

Introduction "
第31・32問のモデルから、一般の所属関係 `E` に戻ります。0 と後者を区別するには、それぞれにどんな元があるかを比べればよいでしょうか。
"

/-- Peano の性質を示す　後者は 0 にならない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  Hint "後者が 0 と一致すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第1問を使い、`{s} {x}` に必ず入る対象の所属を書いておきます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : {E} {x} ({s} {x}) := TextII.selfMemSucc {E} {s} {hs} {x}`"
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  Hint "今得た所属の右側を、仮定の等式で 0 に替えます。"
  Hint (hidden := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint "`{hz}` は今の所属を否定しています。"
  Hint (hidden := true) "入力例　`exact {hz} {x} {hx}`"
  exact hz x hx

NewTheorem TextII.succNotZero
DisabledTheorem TextII.succNotZero

Conclusion "
### 証明を振り返る
どの `x` も `s x` に属します。もし `s x = z` なら `x` が `z` に属することになり、空性に反します。したがって後者は 0 になりません。
"
