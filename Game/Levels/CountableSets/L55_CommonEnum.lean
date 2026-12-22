import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 55
Title "共通列挙規則の全射性"

Introduction "
第54問の各行で分母だけを替え、分子には同じ整数の列を使ってみます。任意の有理数 r が現れる行と、その行での位置を一緒に指定できますか。
"

/-- 共通列挙規則の全射性。 -/
Statement : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  Hint "任意の有理数を取ります。"
  Hint (hidden := true) "入力例　`intro r`"
  intro r
  Hint "{r} を既約分数で書くと、行を決める値と分子の番号はそれぞれ何でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨(⟨{r}.den, {r}.den_pos⟩, TextII.intEquiv {r}.num), ?_⟩`"
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  Hint "共通列挙規則を展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.commonEnumeration]`"
  simp only [TextII.commonEnumeration]
  Hint "整数の番号付けの逆写像によって分子を復元します。"
  Hint (hidden := true) "入力例　`rw [TextII.intEquiv.symm_apply_apply]`"
  rw [TextII.intEquiv.symm_apply_apply]
  Hint "目標は `↑{r}.num / ↑{r}.den = {r}` です。元の有理数になります。"
  Hint (hidden := true) "入力例　`exact Rat.num_div_den {r}`"
  exact Rat.num_div_den r

NewDefinition TextII.commonEnumeration
NewTheorem TextII.rationalsByDenominator

Conclusion "
### 紙の証明
行には r の正の分母を、位置には `TextII.intEquiv r.num` を使います。`TextII.intEquiv.symm` で分子を取り戻し、分母で割ると r になります。どの分母でも同じ計算が使えるので、共通規則による写像は全射です。
"
