import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 33
Title "分割が定める関係を列挙する"

Introduction "
各ブロック内で順序対を作ります。同じ数を二度使う場合も数えます。長い列挙を再入力せず、`Set.mem_ofPred_eq` で左辺の条件だけを開きます。
"

/-- 分割が定める関係を列挙する。 -/
Statement : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  Hint (strict := true) "関係を表す集合の等号に外延性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の順序対 p を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro p`"
  intro p
  Hint (strict := true) "順序対を二つの成分に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {p} with ⟨a, b⟩`"
  rcases p with ⟨a, b⟩
  Hint (strict := true) "左辺だけを、順序対の二成分が同じブロックに入るという条件に戻します。右辺の列挙はそのままで構いません。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_ofPred_eq]`"
  rw [Set.mem_ofPred_eq]
  Hint (strict := true) "同じブロックに属する条件を前問の定理で展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.blockRelIff]`"
  rw [TextII.blockRelIff]
  Hint (strict := true) "二つのブロックを、それぞれ二つの自然数からなる集合に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.oddBlock, TextII.evenBlock]`"
  simp only [TextII.oddBlock, TextII.evenBlock]
  Hint (strict := true) "列挙された集合への所属を、候補のどれかと等しいという選言にします。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint (strict := true) "順序対の等号を第一成分と第二成分の等号に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.pairEqIff]`"
  simp only [TextII.pairEqIff]
  Hint (strict := true) "残った自然数の等号と論理式の組み合わせを確認します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.blockRelIff TextII.blockPairs

Conclusion "
### 紙の証明
{1,3} からは (1,1), (1,3), (3,1), (3,3) が得られ、{2,4} からも同様に四組が得られます。二つの成分が同じブロックに属する条件はこの八組で尽き、各組は実際に条件を満たします。
"
