import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 28
Title "全射性：帰納段階"

Introduction "
組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

第二成分が0か後続かに分けます。
"

/-- 全射性：帰納段階。 -/
Statement (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  Hint (strict := true) "現在の番号を持つ組を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {ih} with ⟨⟨a, b⟩, h⟩`"
  rcases ih with ⟨⟨a, b⟩, h⟩
  Hint (strict := true) "第二成分が0か後続かに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {b} with _ | {b}`"
  rcases b with _ | b
  Hint (strict := true) "第二成分が0なら次の対角線へ進みます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨(0, {a} + 1), TextII.diagNextRow {a} {k} {h}⟩`"
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  Hint (strict := true) "後続なら同じ対角線の次の組を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨({a} + 1, {b}), TextII.diagNextWithin {a} {b} {k} {h}⟩`"
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩

NewTheorem TextII.diagNextWithin

Conclusion "
### 証明を振り返る
番号 k の点の第二成分が 0 なら次の対角線へ、正なら同じ対角線の隣へ進めます。どちらの場合も k + 1 の点が見つかります。
"
