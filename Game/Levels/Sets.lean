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
### 第6回：集合と要素
ここから集合論に入ります。`Set α` は型 α の元を持つ集合です。所属は命題関数、包含は全称量化と含意で表現できます。

第1〜6問では列挙・条件指定・外延性、第7〜14問では包含・集合の等号・空集合、第15〜19問では集合を元とする集合と混合集合、第20〜24問では数・一点集合・空集合の区別を学びます。

ゲームの証明入力欄では一手ずつ進め、複数ゴールは先頭から処理しましょう。型エラーと偽の命題は異なります。第15問でこの違いを確認します。数と集合を同時に扱う例は簡易的な符号 `Obj` を使います。第12・19・24問の最後に紙で考える課題があります。
"
Conclusion "
### 所属と包含を読み分ける
`x ∈ A` は一つの対象が A の元かどうかを表し、`B ⊆ A` は B のすべての元が A に入ることを表します。第18・19問と第21・22問では、一点集合が元であるという主張と、部分集合であるという主張の真偽が異なりました。数、一点集合、空集合の符号を使うと、その違いを明確にできます。

### 集合の等号と空集合
第5・6・10〜12問で使ったように、任意の元について所属が同値であることを示す外延性、または双方向の包含から集合の等号を証明できます。第13問で確かめたように、空集合には元がないので、どの集合にも含まれます。第23・24問では空集合の包含が成り立っても、空集合そのものが右側の元になるとは限らないことを学びました。

次の第7回「集合演算」では、元の所属条件を使って集合の和・共通部分・補集合を調べます。
"
