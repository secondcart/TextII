import Game.Doc.CoreObjects
import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 63
Title "√2 の切断には有理数の上限がない"

Introduction "
上界はあるのに、その中で最小のものがないということが起こるでしょうか。第60問の切断について、上限を有理数の中で探します。

ここでは平方が 2 になる有理数はないことを、仮定 `hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2` として与えます。`IsLUB` の二つの条件は、上界であることと、どの上界以下でもあることです。
"

/-- √2 の切断には有理数の上限がない。 -/
Statement (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  Hint "有理数の上限が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "その値と `IsLUB` の証明を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨s, hs⟩`"
  rcases h with ⟨s, hs⟩
  Hint (strict := true) "上限が正だと示すため、平方が 2 未満である正の整数を一つ切断の中に見つけます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num`"
  have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num
  Hint (strict := true) "上限は上界でもあります。`{hs}.1` を今の所属の証明に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : (1 : ℚ) ≤ {s} := {hs}.1 {h1}`"
  have hle : (1 : ℚ) ≤ s := hs.1 h1
  Hint (strict := true) "この下限から、更新式に必要な正値性を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {s} := by linarith`"
  have hp : 0 < s := by linarith
  Hint (strict := true) "候補の平方が 2 未満かどうかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hlt : {s} ^ 2 < 2`"
  by_cases hlt : s ^ 2 < 2
  Hint (strict := true) "第58問で、更新した値が切断から出ないことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : TextII.sqrtStep {s} ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow {s} {hp} {hlt})`"
  have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)
  Hint "第57問による増加と、`{hs}.1` が与える上界の条件を比べてください。"
  Hint (hidden := true) "入力例　`exact (not_lt_of_ge ({hs}.1 {hm})) (TextII.sqrtStepLarger {s} {hp} {hlt})`"
  exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)
  Hint (strict := true) "残った場合は `{hNoSquare}` で等号を除き、平方が 2 を超えると示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hgt : 2 < {s} ^ 2 := lt_of_le_of_ne (le_of_not_gt {hlt}) (Ne.symm ({hNoSquare} {s}))`"
  have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))
  Hint (strict := true) "第62問を使って、正値性、狭義の減少、平方の評価を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.sqrtStepAbove {s} {hp} {hgt} with ⟨hp', hlt', hsq'⟩`"
  rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩
  Hint (strict := true) "第61問で新しい値も上界だと示します。`upperBounds` は上界全体の集合です。"
  Hint (hidden := true) (strict := true) "入力例　`have hub : TextII.sqrtStep {s} ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ {hp'} {hsq'}`"
  have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'
  Hint "`{hs}.2` を新しい上界に適用すると、上限より小さいことと矛盾します。"
  Hint (hidden := true) "入力例　`exact (not_lt_of_ge ({hs}.2 {hub})) {hlt'}`"
  exact (not_lt_of_ge (hs.2 hub)) hlt'

NewDefinition IsLUB upperBounds
NewTheorem TextII.sqrtStepAbove lt_of_le_of_ne

Conclusion "
### 証明を振り返る
1 は切断に属するので、上限候補 s は正です。s² < 2 なら、更新後の値は切断内にあり s より大きく、上界の条件に反します。s² > 2 なら、更新後の値は s より小さな上界となり、最小性に反します。s² = 2 は仮定で除かれます。したがってこの切断には有理数の上限がありません。

`by_cases` で調べたのは有理数の大小です。この分岐には、任意の命題についての古典的な排中律を持ち込む必要はありません。

### 紙で考える課題
1 から始め、`TextII.sqrtStep` を 2 回適用して、値とその平方を表にしましょう。何回続けても値が増え、平方が 2 未満にとどまるのはなぜですか。さらに、この数列に有理数の上限がないことを示し、第63問の切断全体についても結論を導いてください。平方が 2 の有理数が存在しないことは仮定して構いません。
"
