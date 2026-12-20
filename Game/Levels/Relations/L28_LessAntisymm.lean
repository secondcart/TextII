import Game.Topics.Relations

World "Relations"
Level 28
Title "補充演習：厳密な大小関係の反対称性"

Introduction "
第27問の関係が反対称かどうかを調べます。`a < b` と `b < a` が同時に成り立つと仮定すると、何が起こるでしょうか。
"

/-- 補充演習：厳密な大小関係の反対称性。 -/
Statement : TextII.RelAntisymm TextII.lessRel := by
  Hint "反対称性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelAntisymm`"
  unfold TextII.RelAntisymm
  Hint "双方向の厳密な大小関係を仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab hba`"
  intro a b hab hba
  Hint "まず {hab} を、元の順序での厳密な不等式に直します。"
  Hint (hidden := true) "入力例　`change {a} < {b} at {hab}`"
  change a < b at hab
  Hint "次に {hba} も不等式に直し、向きを比べてみましょう。"
  Hint (hidden := true) "入力例　`change {b} < {a} at {hba}`"
  change b < a at hba
  Hint "二つの不等式が矛盾するので結論を導けます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
`a < b` と `b < a` が同時に成り立つと、推移性から `a < a` が従い、矛盾します。したがって、両方を仮定して `a = b` を結論する含意は成り立ちます。第27問と合わせると、反射性がなくても反対称性は成り立つと分かります。

### 紙で考える課題
対称性と反対称性を同時に満たす関係を一つ挙げ、両方の定義を確かめてください。さらに、対称でも反対称でもない関係を一つ挙げて、「対称でない」と「反対称である」の違いを説明しましょう。
"
