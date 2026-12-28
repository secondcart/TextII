import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 33
Title "ブロック族が定める関係を列挙する"

Introduction "
第32問のブロック族が ℕ 上に定める関係を、順序対の集合として表します。どちらのブロックにも属さない数は、順序対の成分になれるでしょうか。同じ数を二度使う組も数えてみましょう。

`Set.mem_ofPred_eq` を使うと、右辺の列挙を入力し直さずに左辺の所属条件を取り出せます。
"

/-- ブロック族が定める関係を列挙する。 -/
Statement : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  Hint "順序対 p を任意に取り、外延性で左辺の関係と右辺の列挙を比べましょう。"
  Hint (hidden := true) "入力例　`ext p`"
  ext p
  Hint "順序対を二つの成分に分けます。"
  Hint (hidden := true) "入力例　`rcases {p} with ⟨a, b⟩`"
  rcases p with ⟨a, b⟩
  Hint "左辺だけを、順序対の二成分が同じブロックに入るという条件に戻します。右辺の列挙はそのままで構いません。"
  Hint (hidden := true) "入力例　`rw [Set.mem_ofPred_eq]`"
  rw [Set.mem_ofPred_eq]
  Hint "第32問の `TextII.blockRelIff` で、同じブロックに属する条件を展開します。"
  Hint (hidden := true) "入力例　`rw [TextII.blockRelIff]`"
  rw [TextII.blockRelIff]
  Hint "二つのブロックを、それぞれ二つの自然数からなる集合に戻します。"
  Hint (hidden := true) "入力例　`simp only [TextII.oddBlock, TextII.evenBlock]`"
  simp only [TextII.oddBlock, TextII.evenBlock]
  Hint "列挙された集合への所属を、候補のどれかと等しいという選言にします。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "順序対の等号を第一成分と第二成分の等号に分けます。"
  Hint (hidden := true) "入力例　`simp only [TextII.pairEqIff]`"
  simp only [TextII.pairEqIff]
  Hint "残った自然数の等号と論理式の組み合わせを確認します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.blockRelIff TextII.blockPairs

Conclusion "
### 紙の証明
`{1, 3}` の中では `(1, 1)`、`(1, 3)`、`(3, 1)`、`(3, 3)` の四組を作れます。`{2, 4}` でも同様に四組です。二つのブロックは交わらず、外の数はどちらの成分にも現れないので、関係に属する順序対はちょうど八組です。
"
