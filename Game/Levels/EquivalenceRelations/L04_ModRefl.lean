import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 4
Title "任意の法についての反射性"

Introduction "
法 d を任意の整数に広げます。どの m についても m と自分自身との差は同じです。その差を d 倍で表してください。
"

/-- 任意の法についての反射性。 -/
Statement (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  Hint (strict := true) "任意の整数 m を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro m`"
  intro m
  Hint (strict := true) "合同関係の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint (strict := true) "{m}-{m}={d}*0 となる証人 0 を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint (strict := true) "整式の等式を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
任意の m に対して m−m = 0 = d×0 です。証人を 0 に選べるので反射性が成り立ちます。割り算をしていないため d = 0 でも成立します。
"
