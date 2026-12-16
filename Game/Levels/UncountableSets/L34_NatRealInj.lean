import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 34
Title "自然数から実数への単射"

Introduction "自然数から実数への単射。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 自然数から実数への単射。 -/
Statement : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  Hint "実数に送った値が等しい二つの自然数を取ります。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint "無名関数を適用した等号を型変換の等号に直します。"
  Hint (hidden := true) "入力例：`change (a : ℝ) = (b : ℝ) at h`。変数名は画面に合わせてください。"
  change (a : ℝ) = (b : ℝ) at h
  Hint "実数への型変換を取り除きます。"
  Hint (hidden := true) "入力例：`exact_mod_cast h`。変数名は画面に合わせてください。"
  exact_mod_cast h


Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 実数に送った値が等しい二つの自然数を取ります。 Lean：`intro a b h`\n2. 定義上等しい具体的な式に読み替える。 無名関数を適用した等号を型変換の等号に直します。 Lean：`change (a : ℝ) = (b : ℝ) at h`\n3. 現在のゴールに対応する証明操作を行う。 実数への型変換を取り除きます。 Lean：`exact_mod_cast h`"
