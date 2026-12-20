import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 4
Title "任意の法についての反射性"

Introduction "
第10回の「差が偶数となる関係」は、法 2 の合同関係 `TextII.modRel 2` です。ここからは法 d を任意の整数に広げます。どの d でも使えるように、割り算をせずに自分自身との合同を示しましょう。
"

/-- 任意の法についての反射性。 -/
Statement (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  Hint "任意の整数 m を取ります。"
  Hint (hidden := true) "入力例　`intro m`"
  intro m
  Hint "合同関係の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint "{m} から {m} 自身を引いた差を、どの法 {d} でも表せる倍率は何ですか。"
  Hint (hidden := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint "整式の等式を証明します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
任意の m に対して m−m = 0 = d×0 です。証人を 0 に選べるので反射性が成り立ちます。割り算をしていないため d = 0 でも成立します。
"
