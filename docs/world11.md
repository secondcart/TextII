# 第11ワールド「同値関係と商集合」

第24回講座（Math215 第II巻第11章、本文169〜173ページ、演習11.8・11.9）に対応。全33問、ヒント223件。教科書本文そのものではなく添付講座に基づく。

## 学習のポイント

- 同値関係は反射性・対称性・推移性を満たす。反対称性は要求しない。
- `TextII.eqClass R a` は集合、`TextII.classes R` は集合の集合。`Quotient (TextII.modSetoid 3)` は商型であり、集合としての商集合と区別する。
- 分割は非空・共通の元があれば一致・全体を覆う、の三条件。型全体に対する定義を用いる。演習11.9 の blocks は有限集合の分割であって ℕ 全体の分割ではない。
- 定理11.6は両方向に構成し、二つの往復が元に戻ることも証明する。
- 法4の商集合では列挙の完全性と代表元の範囲内での相異性を別々に証明する。`%` は正の除数4の場合、負の整数にも0以上4未満の余りを与える。
- `calc` の別解と剰余の計算は `Test/World11Supplement.lean` に収録。ゲームは既習タクティクで平坦に証明する。最後の論理式の組み替えは `tauto` ではなく `omega` を用いる（自然数の等号を含むため）。新しい Mathlib モジュールは追加しない。

- 反射性・対称性・推移性は第10ワールドの `TextII.RelRefl`、`TextII.RelSymm`、`TextII.RelTrans` を再利用する。`Equivalence` は標準の構造のまま。対称性と推移性をまとめる際は `fun` で暗黙引数を明示し、既存定理に渡す。

## 模範解答

### 1. 前回の復習：三つの性質から同値関係へ

同値関係には反射性・対称性・推移性が必要です。反対称性は要求しません。前回の演習10.2の三つの証明を Equivalence という構造にまとめます。

```lean
example : Equivalence TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  exact fun {a b} hab => TextII.evenDiffSymm a b hab
  exact fun {a b c} hab hbc => TextII.evenDiffTrans a b c hab hbc
```

異なる整数でも差が偶数なら同値です。等号とは区別しましょう。

### 2. 3を法とする合同：成立

modRel d m n は m-n=d*k を満たす整数 k が存在することです。第一引数 d を固定すると整数上の二項関係になります。

```lean
example : TextII.modRel 3 1 4 := by
  unfold TextII.modRel
  refine ⟨-1, ?_⟩
  norm_num
```

証人は負の整数でも構いません。

### 3. 3を法とする合同：不成立

1-2 は3の倍数ではありません。合同と仮定して矛盾を導きます。

```lean
example : ¬ TextII.modRel 3 1 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega
```

合同でないことも存在命題の否定として証明できます。

### 4. 任意の法についての反射性

3 に限らず任意の整数 d について証明します。前回の TextII.RelRefl を再利用します。

```lean
example (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  intro m
  unfold TextII.modRel
  refine ⟨0, ?_⟩
  ring
```

証人は d の値によらず 0 です。

### 5. 任意の法についての対称性

m-n=d*k なら n-m=d*(-k) です。証人の符号を変えます。

```lean
example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  intro m n hmn
  rcases hmn with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨-k, ?_⟩
  nlinarith only [hk]
```

法 d が変数なので、積を含む等式は nlinarith で扱いました。

### 6. 任意の法についての推移性

m-n=d*k と n-p=d*l を足すと m-p=d*(k+l) です。

```lean
example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  intro m n p hmn hnp
  rcases hmn with ⟨k, hk⟩
  rcases hnp with ⟨l, hl⟩
  unfold TextII.modRel
  refine ⟨k + l, ?_⟩
  nlinarith only [hk, hl]
```

前回の偶数差と同様、証人の和を選びました。

### 7. 合同関係は同値関係

任意の法について証明した三つの性質をまとめます。d=0 の場合も等号に対応する同値関係です。

```lean
example (d : ℤ) : Equivalence (TextII.modRel d) := by
  constructor
  exact TextII.modRelRefl d
  exact fun {m n} hmn => TextII.modRelSymm d m n hmn
  exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp
```

法3と法4の双方に同じ定理を利用できます。

### 8. 同値類への所属の定義

eqClass R a は R x a が成立する x 全体の集合です。定義自体は任意の二項関係で可能ですが、同値類の性質には Equivalence R が必要です。

```lean
example {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  rfl
```

同値類は元ではなく集合です。

### 9. 代表元自身は同値類に属する

h : Equivalence R は三つの性質をまとめた証明です。h.refl で反射性を取り出します。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  change R a a
  exact h.refl a
```

同値類は必ず空でありません。

### 10. 命題11.4(1)：共通の元を持つ同値類は一致

共通の元 x の存在を仮定します。対称性と推移性で a と b の関係を得てから外延性を使います。共通部分が空でないという教科書の仮定とは古典論理の下で同値です。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  rcases hc with ⟨x, hxa, hxb⟩
  change R x a at hxa
  change R x b at hxb
  have hax : R a x := h.symm hxa
  have hab : R a b := h.trans hax hxb
  apply Set.ext
  intro y
  change R y a ↔ R y b
  constructor
  intro hya
  exact h.trans hya hab
  intro hyb
  exact h.trans hyb (h.symm hab)
```

同値類は完全に一致するか、交わらないかのどちらかです。

### 11. 命題11.4(2)：同値性と同値類の等号

順方向では a が共通の元となります。逆方向では a が自分の同値類に属することと集合の等号を使います。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  constructor
  intro hab
  apply TextII.classEqOfCommon h a b
  refine ⟨a, ?_, ?_⟩
  exact h.refl a
  exact hab
  intro heq
  have ha : a ∈ TextII.eqClass R a := h.refl a
  rw [heq] at ha
  exact ha
```

同値類の等号を関係の証明へ帰着できるようになりました。

### 12. 合同な整数の同値類は等しい

3 と 0 は3を法として合同です。命題11.4(2)を使い、集合の等号を整数の等式へ帰着します。

```lean
example : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp
  refine ⟨1, ?_⟩
  norm_num
```

異なる代表元が同じ同値類を表すことを証明しました。

### 13. 分割の準備：各同値類は空でない

classes R は同値類全体の集合です。S がその元なら、ある a の同値類として表せます。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  rcases hS with ⟨a, heq⟩
  subst S
  exact ⟨a, h.refl a⟩
```

分割の第一条件を証明しました。

### 14. 分割の準備：交わるブロックは一致する

二つのブロックをそれぞれ同値類に置き換え、命題11.4(1)を利用します。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  rcases hS with ⟨a, ha⟩
  subst S
  rcases hT with ⟨b, hb⟩
  subst T
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩
```

分割の第二条件を証明しました。

### 15. 分割の準備：同値類で全体を覆う

任意の x を含む同値類を一つ選びます。classes R は集合を元とする集合です。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  exact ⟨x, rfl⟩
  exact h.refl x
```

分割の第三条件を証明しました。

### 16. 定理11.6前半：同値関係から分割を作る

IsPartition は型全体の分割を表します。空でない、異なるブロックは交わらない、全体を覆う、という三条件を先ほどの定理でまとめます。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  unfold TextII.IsPartition
  constructor
  intro S hS
  exact TextII.classNonempty h S hS
  constructor
  intro S hS T hT x hxS hxT
  exact TextII.classOverlap h S T hS hT x hxS hxT
  intro x
  exact TextII.classCover h x
```

同値関係から集合の分割を構成できました。

### 17. 分割から作る関係：反射性

sameBlock P a b は a と b が同じブロックに属することです。全体を覆う条件から a を含むブロックを選べます。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  intro a
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  exact ⟨S, hS, ha, ha⟩
```

分割から作った関係は反射的です。

### 18. 分割から作る関係：対称性

同じブロックに属するという関係は、分割の条件がなくても対称的です。

```lean
example {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  intro a b hab
  rcases hab with ⟨S, hS, ha, hb⟩
  exact ⟨S, hS, hb, ha⟩
```

対称性の証明では所属の順序を入れ替えるだけです。

### 19. 分割から作る関係：推移性

a,b が S に属し、b,c が T に属すると仮定します。b が共通の元なので分割の第二条件から S=T となります。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  intro a b c hab hbc
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hbc with ⟨T, hT, hbT, hc⟩
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  rw [← hST] at hc
  exact ⟨S, hS, ha, hc⟩
```

共通の元が二つのブロックを結び付けました。

### 20. 定理11.6後半：分割から同値関係を作る

分割から作った関係の三つの性質をまとめます。空でない条件はこの方向では直接不要ですが、分割の復元に必要です。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  constructor
  exact TextII.sameBlockRefl hP
  exact fun {a b} hab => TextII.sameBlockSymm P a b hab
  exact fun {a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc
```

同値関係と分割の二方向の構成ができました。

### 21. 定理11.6：同値関係を一往復して復元する

同値関係から同値類全体を作り、同じ同値類に属する関係を作ります。元の関係と同値であることを証明します。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  constructor
  intro hab
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hS with ⟨c, heq⟩
  subst S
  change R a c at ha
  change R b c at hb
  exact h.trans ha (h.symm hb)
  intro hab
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩
```

各 a,b について元の関係を復元できました。

### 22. 分割の復元の準備：ブロックと同値類の一致

a がブロック S に属するとき、a の新しい同値類は S そのものになります。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  apply Set.ext
  intro x
  change TextII.sameBlock P x a ↔ x ∈ S
  constructor
  intro hx
  rcases hx with ⟨T, hT, hxT, haT⟩
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  rw [← hTS]
  exact hxT
  intro hx
  exact ⟨S, hS, hx, ha⟩
```

分割を復元するための補助定理です。

### 23. 定理11.6：分割を一往復して復元する

分割から関係を作り、同値類を集めると元の分割に戻ることを示します。今回はブロックの非空性も使用します。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  apply Set.ext
  intro S
  constructor
  intro hS
  rcases hS with ⟨a, heq⟩
  subst S
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  rw [TextII.blockClassEq hP T hT a ha]
  exact hT
  intro hS
  rcases hP.1 S hS with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [TextII.blockClassEq hP S hS a ha]
```

同値関係と分割の構成が互いに逆であることを確認しました。

### 24. 商型：同値な代表元は等しい

modSetoid d は合同関係と同値性の証明をまとめた Setoid です。ModThree は法3の商型です。q3 は整数から商型の元を作ります。教科書の同値類の集合と Lean の商型は型としては異なります。

```lean
example : TextII.q3 1 = TextII.q3 4 := by
  change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 4
  apply Quotient.sound
  change TextII.modRel 3 1 4
  refine ⟨-1, ?_⟩
  norm_num
```

Quotient.sound は同値性から商型の等号を導きます。

### 25. 商型：同値でない代表元は異なる

商型で等しいと仮定し、代表元が合同だと導いて矛盾させます。

```lean
example : TextII.q3 1 ≠ TextII.q3 2 := by
  intro h
  change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 2 at h
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  rcases hr with ⟨k, hk⟩
  omega
```

Quotient.exact は商型の等号から代表元の同値性を取り出します。

### 26. 演習11.8-A：法4の同値類の具体的な形

class4 r は法4の合同関係での r の同値類です。x-r=4*k と x=4*k+r の同値を示します。

```lean
example (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  apply Set.ext
  intro x
  change (∃ k : ℤ, x - r = 4 * k) ↔ (∃ k : ℤ, x = 4 * k + r)
  constructor
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
```

各同値類を整数の一次式で表せました。

### 27. 演習11.8-B準備：整数は剰余と合同

正の除数4に対する整数の剰余は0以上4未満です。商 n/4 と剰余 n%4 の関係を使います。

```lean
example (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  refine ⟨n / 4, ?_⟩
  omega
```

負の整数でも同じ証明が成立します。

### 28. 演習11.8-B準備：剰余は四通り

整数の剰余は正の除数4に対して0以上4未満なので、四つの整数のどれかです。

```lean
example (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega
```

同値類の列挙には候補が尽くされていることが必要です。

### 29. 演習11.8-B：同値類は四つの候補に限られる

整数 n とその剰余は合同であり、同値類の等号が得られます。剰余の四つの場合に分けます。

```lean
example (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  have heq : TextII.class4 n = TextII.class4 (n % 4) := (TextII.classEqIff (TextII.modRelEquiv 4) n (n % 4)).mp (TextII.mod4Remainder n)
  have hr := TextII.mod4RemainderCases n
  rcases hr with h0 | h1 | h2 | h3
  left
  rw [h0] at heq
  exact heq
  right
  left
  rw [h1] at heq
  exact heq
  right
  right
  left
  rw [h2] at heq
  exact heq
  right
  right
  right
  rw [h3] at heq
  exact heq
```

四つの候補で全てを尽くしました。まだ相異性の証明が必要です。

### 30. 演習11.8-C：四つの同値類は互いに異なる

0以上4未満の異なる代表元の差は-3から3の間の非零整数です。その差は4の倍数にはなりません。

```lean
example (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  intro heq
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  rcases hr with ⟨k, hk⟩
  omega
```

四つの候補が重複していないことを証明しました。

### 31. 演習11.8総仕上げ：商集合を列挙する

商集合の元が四つの候補で尽くされることを集合の等号として示します。前問の相異性と合わせて、ちょうど四つの元を持つことが分かります。

```lean
example : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  apply Set.ext
  intro S
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro hS
  rcases hS with ⟨n, heq⟩
  subst S
  exact TextII.mod4Four n
  intro hS
  rcases hS with h0 | h1 | h2 | h3
  subst S
  exact ⟨0, rfl⟩
  subst S
  exact ⟨1, rfl⟩
  subst S
  exact ⟨2, rfl⟩
  subst S
  exact ⟨3, rfl⟩
```

法4の商集合の列挙が完成しました。

### 32. 演習11.9準備：二つのブロックへの所属条件

oddBlock は1,3、evenBlock は2,4を含みます。blocks は1,2,3,4の集合の分割ですが、自然数全体の分割ではありません。したがって IsPartition blocks を仮定せず、同じブロックに属する条件だけを扱います。

```lean
example (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  constructor
  intro h
  rcases h with ⟨S, hS, ha, hb⟩
  simp only [TextII.blocks, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with hS | hS
  subst S
  left
  exact ⟨ha, hb⟩
  subst S
  right
  exact ⟨ha, hb⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  change TextII.oddBlock = TextII.oddBlock ∨ TextII.oddBlock = TextII.evenBlock
  left
  rfl
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  change TextII.evenBlock = TextII.oddBlock ∨ TextII.evenBlock = TextII.evenBlock
  right
  rfl
```

二つのブロックのどちらかに双方が属することと同値です。

### 33. 演習11.9：分割が定める関係を列挙する

二つのブロックから各4個の順序対が得られます。前問の定理で所属を展開し、第9ワールドの順序対の等号の定理を使います。

```lean
example : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  apply Set.ext
  intro p
  rcases p with ⟨a, b⟩
  change TextII.sameBlock TextII.blocks a b ↔ (a, b) ∈ ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ))
  rw [TextII.blockRelIff]
  simp only [TextII.oddBlock, TextII.evenBlock, Set.mem_insert_iff, Set.mem_singleton_iff, TextII.pairEqIff]
  omega
```

全8個の順序対が関係を満たすことと、それ以外がないことを一つの等号で示しました。
