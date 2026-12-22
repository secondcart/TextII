import Game.Topics.CountableSets

open Set
open scoped Classical

World "CountableSets"
Level 32
Title "最初の番号の最小性"

Introduction "
第31問の値の復元だけでは、選んだ番号が最初だとは言えません。別の出現位置 n が与えられたら、どんな不等式を示す必要がありますか。
"

/-- 最初の番号の最小性。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  Hint "`TextII.firstIndex` を開き、最小の番号と他の候補を比べる形にします。"
  Hint (hidden := true) "入力例　`unfold TextII.firstIndex`"
  unfold TextII.firstIndex
  Hint "条件を満たす任意の番号は最初の番号以上です。"
  Hint (hidden := true) "入力例　`exact Nat.find_min' ({he} {a}) {hn}`"
  exact Nat.find_min' (he a) hn

NewTheorem Nat.find_min' TextII.firstIndexSpec

Conclusion "
### 証明を振り返る
`hn : e n = a` は n も候補の一つであることを示します。`Nat.find_min'` にこれを渡すと、最初の番号は n 以下です。第31問と同じく判定に古典論理を使います。最小の自然数という規則で番号が一意に決まります。
"
