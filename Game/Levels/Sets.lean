import Game.Levels.Sets.L01_ListedMembership
import Game.Levels.Sets.L02_ListedNonmembership
import Game.Levels.Sets.L03_PredicateSet
import Game.Levels.Sets.L04_PredicateHypothesis
import Game.Levels.Sets.L05_OrderIrrelevant
import Game.Levels.Sets.L06_DuplicatesIrrelevant
import Game.Levels.Sets.L07_SubsetDefinition
import Game.Levels.Sets.L08_SingletonSubset
import Game.Levels.Sets.L09_SubsetTrans
import Game.Levels.Sets.L10_EqualityBothSubsets
import Game.Levels.Sets.L11_Antisymm
import Game.Levels.Sets.L12_SquareInterval
import Game.Levels.Sets.L13_EmptySubset
import Game.Levels.Sets.L14_EmptyUnique
import Game.Levels.Sets.L15_SetOfSets
import Game.Levels.Sets.L16_MixedNumber
import Game.Levels.Sets.L17_MixedSingleton
import Game.Levels.Sets.L18_MixedDouble
import Game.Levels.Sets.L19_MixedDoubleSubset
import Game.Levels.Sets.L20_ExerciseMember
import Game.Levels.Sets.L21_ExerciseSingletonNotMember
import Game.Levels.Sets.L22_ExerciseSingletonSubset
import Game.Levels.Sets.L23_ExerciseEmptySubset
import Game.Levels.Sets.L24_ExerciseEmptyNotMember

World "Sets"
Title "第6回　集合と要素"
Introduction "
`A = {1, 2}` のとき、「1 は A の元である」と「{1} は A の部分集合である」は、どうつながっているでしょうか。

`1 ∈ A` と `{1} ⊆ A` と `{1} ∈ A` を比べます。元が一つ属することと、ある集合のすべての元が属することを、第4回の量化記号と第5回の推論で読み分けましょう。

`Set α` は α の元からなる集合の型です。第15問では、型が合わずに書けない式と、書けても偽になる命題を区別します。第16問からは数と集合の両方を表せる符号 `TextII.Obj` を使います。

第12・19・24問には、クリア後に紙で考える課題があります。[第6回の解説](https://github.com/secondcart/TextII/blob/main/docs/world06.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 所属と包含を読み分ける
`x ∈ A` は一つの対象が A の元かどうかを表し、`B ⊆ A` は B のすべての元が A に入ることを表します。`A = {1, 2}` なら `1 ∈ A` なので、1 だけを元とする `{1}` は A の部分集合です。第18・19問と第21・22問では、一点集合が元であるという主張と、部分集合であるという主張の真偽が異なりました。数、一点集合、空集合の符号を使うと、その違いを明確にできます。

### 集合の等号と空集合
第5・6・10〜12問で使ったように、任意の元について所属が同値であることを示す外延性、または双方向の包含から集合の等号を証明できます。第13問で確かめたように、空集合には元がないので、どの集合にも含まれます。第23・24問では空集合の包含が成り立っても、空集合そのものが右側の元になるとは限らないことを学びました。

### 背理法と排中律

第12問で `x ^ 2 < 4` から `-2 < x` と `x < 2` を導くときは、`by_contra` でそれぞれの否定を仮定し、実数の大小に関する排中律を使いました。逆向きは、二つの正の数の積が正になることから直接示せます。第13問の空集合の包含も、空集合に属するという仮定から矛盾を得るだけなので、排中律は要りません。

次の第7回「集合演算」では、元の所属条件を使って集合の和・共通部分・補集合を調べます。
"
