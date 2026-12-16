import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 28
Title "成分一致の帰納段階"

Introduction "成分一致の帰納段階。\n\nこの問題の最初の方針：仮定を置くか、任意の対象を固定する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 成分一致の帰納段階。 -/
Statement (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  Hint "列を任意のものとして取り、値の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint (strict := true) "尾部の値の一致を取り出します。"
  Hint (hidden := true) "入力例：`have ht := TextII.tailEq a b h`。変数名は画面に合わせてください。"
  have ht := TextII.tailEq a b h
  Hint "尾部に帰納法の仮定を適用します。尾部の第n成分は元の第n+1成分です。"
  Hint (hidden := true) "入力例：`exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht`。変数名は画面に合わせてください。"
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht

NewTheorem TextII.tailEq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 列を任意のものとして取り、値の等号を仮定します。 Lean：`intro a b h`\n2. 後で利用する中間結果を証明する。 尾部の値の一致を取り出します。 Lean：`have ht := TextII.tailEq a b h`\n3. 得られた証明を現在の結論に適用する。 尾部に帰納法の仮定を適用します。尾部の第n成分は元の第n+1成分です。 Lean：`exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht`"
