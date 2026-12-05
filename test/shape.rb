# frozen_string_literal: true

module Shape
  module_function

  def encode(value, shape, named = {})
    return value if shape == "nat"
    return value ? 1 : 0 if shape == "bool"
    return encode(value, named.fetch(shape), named) if shape.is_a?(String)

    named[shape["name"]] = shape unless shape["name"].empty?
    ctors = shape.fetch("ind")
    tag = ctors.index { |name, _| name == value.fetch("ctor") }
    fields = value.fetch("fields").zip(ctors[tag][1]).map { |v, s| encode(v, s, named) }
    fields.empty? ? tag : Fixture::Lydite::Ctor.new(tag, fields)
  end

  def decode(value, shape, named = {})
    return value if shape == "nat"
    return value == 1 if shape == "bool"
    return decode(value, named.fetch(shape), named) if shape.is_a?(String)

    named[shape["name"]] = shape unless shape["name"].empty?
    name, field_shapes = shape.fetch("ind").fetch(Fixture::Lydite.tag(value))
    objs = value.is_a?(Integer) ? [] : value.objs
    {"ctor" => name, "fields" => objs.zip(field_shapes).map { |v, s| decode(v, s, named) }}
  end
end
