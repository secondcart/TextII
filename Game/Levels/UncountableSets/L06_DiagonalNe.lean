import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 6
Title "対角線で作った列は各列と異なる"

Introduction "対角線で作った列は各列と異なる。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 対角線で作った列は各列と異なる。 -/
Statement (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  Hint "二つの列が等しいと仮定し、矛盾を導きます。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "列を第n成分に送る写像を等号の両辺に適用します。"
  Hint (hidden := true) "入力例：`have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h`。変数名は画面に合わせてください。"
  have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h
  Hint "演習20.3の成分の不一致と矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.exercise20_3 f n hn`。変数名は画面に合わせてください。"
  exact TextII.exercise20_3 f n hn

NewTheorem TextII.exercise20_3

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの列が等しいと仮定し、矛盾を導きます。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 列を第n成分に送る写像を等号の両辺に適用します。 Lean：`have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h`\n3. 得られた証明を現在の結論に適用する。 演習20.3の成分の不一致と矛盾します。 Lean：`exact TextII.exercise20_3 f n hn`"
