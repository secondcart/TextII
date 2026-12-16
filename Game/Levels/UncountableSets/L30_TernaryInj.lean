import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 30
Title "三進級数による写像は単射"

Introduction "三進級数による写像は単射。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 三進級数による写像は単射。 -/
Statement : Function.Injective TextII.ternary := by
  Hint "二つの列の三進級数の値が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint "列の等号を任意の成分の等号に帰着します。"
  Hint (hidden := true) "入力例：`funext n`。変数名は画面に合わせてください。"
  funext n
  Hint "数学的帰納法で証明した成分の一致を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.digitEq n a b h`。変数名は画面に合わせてください。"
  exact TextII.digitEq n a b h

NewTheorem TextII.digitEq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの列の三進級数の値が等しいと仮定します。 Lean：`intro a b h`\n2. 任意の入力での値の一致を示す。 列の等号を任意の成分の等号に帰着します。 Lean：`funext n`\n3. 得られた証明を現在の結論に適用する。 数学的帰納法で証明した成分の一致を利用します。 Lean：`exact TextII.digitEq n a b h`"
