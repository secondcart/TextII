import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 29
Title "数学的帰納法で全成分の一致を得る"

Introduction "
第26問の先頭の一致と第28問の一段進める議論を、すべての位置に広げましょう。

成分番号 n について帰納します。途中で尾部に取り替えられるように、二列は結論の中で「任意」としておくのが要点です。
"

/-- 数学的帰納法で全成分の一致を得る。 -/
Statement (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  Hint "帰納する変数 {n} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) "入力例　`revert {n}`"
  revert n
  Hint "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint "最初は添字が 0 の場合です。"
  Hint (hidden := true) "入力例　`exact TextII.headEq`"
  exact TextII.headEq
  Hint "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.digitEqStep`"
  exact TextII.digitEqStep

NewTheorem TextII.digitEqStep

Conclusion "
### 紙の証明
第 0 成分の一致は第26問で示しました。任意の二列について第 n 成分の一致が分かれば、第28問から第 (n + 1) 成分も一致します。数学的帰納法により、すべての位置で一致します。
"
