import Game.Topics.Relations

World "Relations"
Level 28
Title "補充演習：厳密な大小関係の反対称性"

Introduction "
厳密な大小関係も反対称的です。a < b と b < a は同時に成立しないためです。対称性の否定とは異なることを確認します。
"

/-- 補充演習：厳密な大小関係の反対称性。 -/
Statement : TextII.RelAntisymm TextII.lessRel := by
  Hint (strict := true) "反対称性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelAntisymm`"
  unfold TextII.RelAntisymm
  Hint (strict := true) "双方向の厳密な大小関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab hba`"
  intro a b hab hba
  Hint (strict := true) "{hab} を不等式にします。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {a} < {b} at {hab}`"
  change a < b at hab
  Hint (strict := true) "{hba} も不等式にします。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {b} < {a} at {hba}`"
  change b < a at hba
  Hint (strict := true) "二つの不等式が矛盾するので結論を導けます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
a < b と b < a を同時に仮定すれば、推移性により a < a となり矛盾する。したがって両方を仮定して a = b を導くという含意は成り立つ。反射性がなくても反対称性は成立し得る。
"
