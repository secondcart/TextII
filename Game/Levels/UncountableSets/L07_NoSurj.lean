import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 7
Title "どの列挙も全射ではない"

Introduction "どの列挙も全射ではない。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- どの列挙も全射ではない。 -/
Statement (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  Hint "全射性を仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint "対角線で作った列にも原像があるはずです。"
  Hint (hidden := true) "入力例：`rcases hf (TextII.diagonal f) with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  Hint "列全体の不一致に、向きを逆にした等号を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.diagonalNe f n hn.symm`。変数名は画面に合わせてください。"
  exact TextII.diagonalNe f n hn.symm

NewTheorem TextII.diagonalNe

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全射性を仮定します。 Lean：`intro hf`\n2. 仮定を分解し、必要な証人や条件を取り出す。 対角線で作った列にも原像があるはずです。 Lean：`rcases hf (TextII.diagonal f) with ⟨n, hn⟩`\n3. 得られた証明を現在の結論に適用する。 列全体の不一致に、向きを逆にした等号を適用します。 Lean：`exact TextII.diagonalNe f n hn.symm`"
