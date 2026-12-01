# ForCSlib

Shared computer-science foundations developed against CSlib's objects and interfaces,
using upstream paths and namespaces.
There are currently no staged Lean modules. Before extending or modifying this directory,
read [Development](../AGENTS.md).

Reuse record: inspected `Cslib/Foundations/Syntax/Context.lean` and reused `HasHContext` in
`QWIRE/Composition/Context.lean`. This is a heterogeneous syntactic-hole interface, not a linear-resource
typing context. Named resources, allocation and binder elimination remain QWIRE-specific;
the List/Fin search found no additional general CS gap for this work.
