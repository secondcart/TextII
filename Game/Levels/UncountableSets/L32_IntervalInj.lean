import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 32
Title "閉区間への写像も単射"

Introduction "閉区間への写像も単射。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 閉区間への写像も単射。 -/
Statement : Function.Injective TextII.ternaryInterval := by
  Hint "閉区間の元として出力が一致する二つの列を取ります。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint (strict := true) "閉区間から実数への値の写像を等号の両辺に適用します。"
  Hint (hidden := true) "入力例：`have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h`。変数名は画面に合わせてください。"
  have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h
  Hint "三進級数の単射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.ternaryInj heq`。変数名は画面に合わせてください。"
  exact TextII.ternaryInj heq

NewDefinition TextII.ternaryInterval

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 閉区間の元として出力が一致する二つの列を取ります。 Lean：`intro a b h`\n2. 後で利用する中間結果を証明する。 閉区間から実数への値の写像を等号の両辺に適用します。 Lean：`have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h`\n3. 得られた証明を現在の結論に適用する。 三進級数の単射性を利用します。 Lean：`exact TextII.ternaryInj heq`"
